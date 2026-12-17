//! Formal prover escalation (`0`-open census & `prove_expr_if_open`) for [`EvalSession`].
//!
//! Enforces Sacred Invariant #5: [`EvalStatus::NonTerminating`] is returned ONLY when backed by
//! a formal `TreeProof::Divergent` certificate (never promoted from an uncertified heuristic cycle).
//! Zero floating-point arithmetic (`0` floats). `wasm32`-clean.

use crate::eval::{EvalBudget, EvalStatus};
use crate::session::{fill_limb_tree, has_nat, EvalSession, SessionEvalResult};
use crate::sym_nat::SymNat;
use limb_codec::prelude::decode_church;
use limb_prove::demand_pos::prove_normal_demand_nodes;
use limb_prove::tree::{TreeProof, TreeProveOpts, TreeProver};
use pimp_codec::{limb_nodes_to_pimp, pimp_to_limb_nodes, Expr, NatToLimb, NodeKind};

/// Maximum sum of effective `Nat` bitspans (`bits - trailing_zeros`) allowed before
/// `NatToLimb::BalancedBinary` conversion.
pub(crate) const MAX_BALANCED_BINARY_SPAN: u64 = 32_768;
/// Maximum input Pimp AST node count allowed for balanced-binary prover escalation.
pub(crate) const MAX_PROVE_EXPR_NODES: usize = 65_536;
/// Maximum expanded Limb preorder node tape length allowed for prover escalation.
pub(crate) const MAX_PROVE_LIMB_NODES: usize = 262_144;

/// Guard against huge `NatToLimb::BalancedBinary` blowups prior to conversion.
#[must_use]
pub(crate) fn balanced_binary_node_guard(expr: &Expr) -> bool {
    if expr.nodes.len() > MAX_PROVE_EXPR_NODES {
        return false;
    }
    let mut total_span = 0u64;
    for node in &expr.nodes {
        if let NodeKind::Nat(c) = &node.kind {
            let tz = c.trailing_zeros().unwrap_or(0);
            let span = c.bits().saturating_sub(tz);
            total_span = total_span.saturating_add(span);
            if total_span > MAX_BALANCED_BINARY_SPAN {
                return false;
            }
        }
    }
    true
}

impl EvalSession {
    /// Escalate a closed (`context == 0`) open evaluation outcome (`StepLimit | NodeLimit | ExpandLimit`)
    /// through the warm [`TreeProver`] (and demand normalization fallback).
    ///
    /// Does NOT escalate [`EvalStatus::Cycle`] (preserving bulk census speed and Sacred Invariant #5).
    /// For `Nat`-bearing expressions, skips `DagEngine` retry, checks [`balanced_binary_node_guard`],
    /// converts via `NatToLimb::BalancedBinary`, and decodes `sym_nat` via `decode_church` without
    /// emitting an unfolded `expr` (which would produce a non-canonical EID).
    pub fn prove_open_result(
        &mut self,
        expr: &Expr,
        res: SessionEvalResult,
        budget: EvalBudget,
    ) -> SessionEvalResult {
        if !matches!(
            res.status,
            EvalStatus::StepLimit | EvalStatus::NodeLimit | EvalStatus::ExpandLimit
        ) {
            return res;
        }
        self.prove_closed_with_prover(expr, res, budget)
    }

    /// Evaluate `expr` at binder depth `context`, escalating closed open/cycle outcomes through
    /// `limb_prove::tree::TreeProver` (and demand normalization) to promote formally certified
    /// divergence to [`EvalStatus::NonTerminating`] (never promoting uncertified heuristic cycles)
    /// or certified normal forms to [`EvalStatus::NormalForm`].
    pub fn prove_expr_if_open(
        &mut self,
        expr: &Expr,
        context: u64,
        budget: EvalBudget,
    ) -> SessionEvalResult {
        let res = self.eval_expr_fast(expr, context, budget);
        if context != 0
            || !matches!(
                res.status,
                EvalStatus::StepLimit
                    | EvalStatus::NodeLimit
                    | EvalStatus::ExpandLimit
                    | EvalStatus::Cycle
            )
        {
            return res;
        }
        self.prove_closed_with_prover(expr, res, budget)
    }

    fn prove_closed_with_prover(
        &mut self,
        expr: &Expr,
        res: SessionEvalResult,
        budget: EvalBudget,
    ) -> SessionEvalResult {
        let expr_has_nat = has_nat(expr);
        if !expr_has_nat {
            if !fill_limb_tree(expr, &mut self.tree_buf) {
                return res;
            }
        } else {
            if !balanced_binary_node_guard(expr) {
                return res;
            }
            let Ok(limb_nodes) = pimp_to_limb_nodes(expr, 0, &mut NatToLimb::BalancedBinary) else {
                return res;
            };
            if limb_nodes.is_empty() || limb_nodes.len() > MAX_PROVE_LIMB_NODES {
                return res;
            }
            self.tree_buf = limb_nodes;
        }

        let opts = TreeProveOpts {
            max_steps: (budget.max_steps as u64).max(4_096),
            max_nodes: (budget.max_nodes as u64).max(100_000),
            grammar_bits: budget.max_pow_bits.max(65_536),
            deep: false,
            ..TreeProveOpts::default()
        };
        let proof = {
            let prover = self.prover.get_or_insert_with(TreeProver::new);
            prover.prove(&self.tree_buf, &opts)
        };
        match proof {
            TreeProof::Divergent { .. } => SessionEvalResult {
                status: EvalStatus::NonTerminating,
                is_cycle: res.is_cycle,
                expr: None,
                sym_nat: None,
                symbol: None,
                steps: res.steps,
            },
            TreeProof::Normal { steps, nf_tree, .. } => {
                let steps_usize = usize::try_from(steps).unwrap_or(usize::MAX);
                if expr_has_nat {
                    let sym_nat = decode_church(&nf_tree).map(SymNat::from_biguint);
                    SessionEvalResult::normal(None, sym_nat, steps_usize)
                } else {
                    SessionEvalResult::normal(Some(limb_nodes_to_pimp(&nf_tree)), None, steps_usize)
                }
            }
            TreeProof::NormalSymbolic { symbol, work } => {
                let sn = symbol
                    .is_church()
                    .then(|| symbol.count().value(opts.grammar_bits).map(SymNat::from_biguint))
                    .flatten();
                SessionEvalResult::symbolic(sn, Some(symbol), work)
            }
            TreeProof::NormalCompact { work, .. } => SessionEvalResult::normal(None, None, work),
            TreeProof::Unknown => {
                if prove_normal_demand_nodes(&self.tree_buf, 64_000) {
                    SessionEvalResult::normal(None, None, res.steps)
                } else {
                    res
                }
            }
        }
    }
}
