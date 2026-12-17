//! Unified reusable evaluation session routing between `Limb`, `DagEngine`, and symbolic towers.
//!
//! Eliminates per-expression workspace reallocations by keeping reusable `Limb` and `DagEngine`
//! instances alongside scratch preorder node buffers. Zero floats (`0` floats). `wasm32`-clean.

use crate::dag::{DagEngine, DagId, DagStatus};
use crate::eval::{EvalBudget, EvalStatus};
use crate::limb_bridge::{eval_closed_symbol_with_engine, has_beta_redex};
use crate::sym_nat::SymNat;
use limb_codec::{Limits, Rank, ResultRow, Status};
use limb_eval::grammar::{Budget as GrammarBudget, Symbol};
use limb_eval::Engine as LimbEngine;
use limb_prove::demand_pos::prove_normal_demand_nodes;
use limb_prove::tree::{TreeProof, TreeProveOpts, TreeProver};
use num_bigint::BigUint;
use num_traits::ToPrimitive;
use pimp_codec::{
    decode_eid, decode_eid_u64_fast, limb_nodes_to_pimp, CodecError, Expr, Node, NodeKind,
};

/// Result of evaluating an expression or `EID` through [`EvalSession`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SessionEvalResult {
    pub status: EvalStatus,
    pub is_cycle: bool,
    pub expr: Option<Expr>,
    pub sym_nat: Option<SymNat>,
    pub symbol: Option<Symbol>,
    pub steps: usize,
}

impl SessionEvalResult {
    #[inline]
    fn limit(status: EvalStatus, steps: usize) -> Self {
        Self { status, is_cycle: false, expr: None, sym_nat: None, symbol: None, steps }
    }
    #[inline]
    fn cycle(steps: usize) -> Self {
        Self { status: EvalStatus::Cycle, is_cycle: true, expr: None, sym_nat: None, symbol: None, steps }
    }
    #[inline]
    fn normal(expr: Option<Expr>, sym_nat: Option<SymNat>, steps: usize) -> Self {
        Self { status: EvalStatus::NormalForm, is_cycle: false, expr, sym_nat, symbol: None, steps }
    }
    #[inline]
    fn symbolic(sym_nat: Option<SymNat>, symbol: Option<Symbol>, steps: usize) -> Self {
        Self { status: EvalStatus::NormalForm, is_cycle: false, expr: None, sym_nat, symbol, steps }
    }
}

/// Reusable thread-local evaluation session combining `Limb` (`Machine` + `Need` + `Grammar`)
/// and Pimp's hash-consed `DagEngine` (`SymNat` + `Repeat` fusion).
pub struct EvalSession {
    limb: LimbEngine,
    dag: DagEngine,
    prover: Option<TreeProver>,
    tree_buf: Vec<limb_codec::Node>,
    out_buf: Vec<limb_codec::Node>,
}

impl Default for EvalSession {
    fn default() -> Self {
        Self::new(EvalBudget::default())
    }
}

#[inline]
pub(crate) fn dag_max_work(budget: EvalBudget) -> usize {
    budget.max_steps.saturating_mul(64).max(4_096)
}

#[inline]
pub(crate) fn has_nat(expr: &Expr) -> bool {
    expr.nodes.iter().any(|n| matches!(n.kind, NodeKind::Nat(_)))
}

#[inline]
fn nats_fit_symbolic(expr: &Expr) -> bool {
    expr.nodes.iter().all(|n| !matches!(&n.kind, NodeKind::Nat(c) if c.bits() > 4096))
}

#[inline]
pub(crate) fn is_mod3_eq2(n: &BigUint) -> bool {
    n.iter_u32_digits()
        .fold(0u64, |acc, d| (acc + u64::from(d)) % 3)
        == 2
}

/// Exact `O(N)` check whether a `Nat`-free beta-normal [`Expr`] at binder depth `context`
/// reads out as a Church numeral under `M AddK(1) Acc(0)` (i.e. `I` or `λf x. f^n x`).
pub(crate) fn is_pure_church_readable(expr: &Expr, context: u64) -> bool {
    let nodes = &expr.nodes;
    let Some(first) = nodes.first() else {
        return false;
    };
    if first.k == 1 {
        return nodes.len() == 1 && first.kind == NodeKind::Var(context);
    }
    if first.k != 2 {
        return false;
    }
    let Some(x_lvl) = context.checked_add(1) else {
        return false;
    };
    let mut i = 0usize;
    loop {
        match nodes[i].kind {
            NodeKind::Var(v) => return v == x_lvl && i + 1 == nodes.len(),
            NodeKind::App { right } => {
                if right != i + 2 || i + 2 >= nodes.len() {
                    return false;
                }
                let lhs = &nodes[i + 1];
                if lhs.k != 0 || lhs.kind != NodeKind::Var(context) || nodes[i + 2].k != 0 {
                    return false;
                }
                i += 2;
            }
            NodeKind::Nat(_) => return false,
        }
    }
}

fn fill_limb_tree(expr: &Expr, buf: &mut Vec<limb_codec::Node>) -> bool {
    buf.clear();
    if expr.nodes.is_empty() {
        return false;
    }
    buf.reserve(expr.nodes.len());
    for n in &expr.nodes {
        match n.kind {
            NodeKind::App { right } => buf.push(limb_codec::Node::app(n.k, right)),
            NodeKind::Var(v) if v != limb_codec::APP => buf.push(limb_codec::Node::var(n.k, v)),
            NodeKind::Var(_) | NodeKind::Nat(_) => return false,
        }
    }
    true
}

fn fast_nat_result(val: BigUint, budget: EvalBudget) -> SessionEvalResult {
    if budget.max_nodes == 0 {
        return SessionEvalResult::limit(EvalStatus::NodeLimit, 0);
    }
    let sym_nat = SymNat::from_biguint(val.clone());
    SessionEvalResult::normal(
        Some(Expr { nodes: vec![Node { k: 0, kind: NodeKind::Nat(val) }] }),
        Some(sym_nat),
        0,
    )
}

impl EvalSession {
    /// Create a reusable [`EvalSession`] pre-sized for `budget`.
    #[must_use]
    pub fn new(budget: EvalBudget) -> Self {
        Self { limb: LimbEngine::default(), dag: DagEngine::new(dag_max_work(budget), budget.max_nat_expand), prover: None, tree_buf: Vec::new(), out_buf: Vec::new() }
    }
    pub fn limb_mut(&mut self) -> &mut LimbEngine { &mut self.limb }
    pub fn dag_mut(&mut self) -> &mut DagEngine { &mut self.dag }
    pub fn prover_mut(&mut self) -> &mut TreeProver { self.prover.get_or_insert_with(TreeProver::new) }
    /// Normalize a `Limb` `LID` (`Rank`) directly at 100% native `Limb` speed (`limb-arith` + `Machine`).
    pub fn eval_lid(&mut self, rank: &Rank, limits: Limits) -> Option<ResultRow> { self.limb.normalize(rank, limits) }

    /// Evaluate `expr` at binder depth `context`, routing `Nat`-free terms through `Limb`
    /// and `Nat`-bearing terms through `DagEngine`, with automatic DAG and symbolic escalation.
    pub fn eval_expr_fast(
        &mut self,
        expr: &Expr,
        context: u64,
        budget: EvalBudget,
    ) -> SessionEvalResult {
        self.eval_expr_with_root(expr, context, budget).0
    }

    pub(crate) fn eval_expr_with_root(
        &mut self,
        expr: &Expr,
        context: u64,
        budget: EvalBudget,
    ) -> (SessionEvalResult, Option<DagId>) {
        if expr.nodes.is_empty() {
            return (SessionEvalResult::limit(EvalStatus::NodeLimit, 0), None);
        }
        if !has_nat(expr) {
            if !has_beta_redex(expr) {
                return if expr.nodes.len() > budget.max_nodes {
                    (SessionEvalResult::limit(EvalStatus::NodeLimit, 0), None)
                } else {
                    (SessionEvalResult::normal(Some(expr.clone()), None, 0), None)
                };
            }
            if !fill_limb_tree(expr, &mut self.tree_buf) {
                return (SessionEvalResult::limit(EvalStatus::NodeLimit, 0), None);
            }
            self.out_buf.clear();
            let limits = Limits {
                context,
                steps: budget.max_steps as u64,
                nodes: budget.max_nodes as u64,
            };
            let Some((status, steps)) =
                self.limb.normalize_tree(&self.tree_buf, limits, &mut self.out_buf)
            else {
                return (SessionEvalResult::limit(EvalStatus::NodeLimit, 0), None);
            };
            let steps_usize = usize::try_from(steps).unwrap_or(usize::MAX);
            match status {
                Status::Normal => (
                    SessionEvalResult::normal(Some(limb_nodes_to_pimp(&self.out_buf)), None, steps_usize),
                    None,
                ),
                Status::Cycle => (SessionEvalResult::cycle(steps_usize), None),
                Status::Steps | Status::Nodes => {
                    let fb = if status == Status::Nodes { EvalStatus::NodeLimit } else { EvalStatus::StepLimit };
                    self.eval_dag_and_escalate(expr, context, budget, false, fb, steps_usize)
                }
            }
        } else {
            self.eval_dag_and_escalate(expr, context, budget, true, EvalStatus::StepLimit, 0)
        }
    }

    fn eval_dag_and_escalate(
        &mut self,
        expr: &Expr,
        context: u64,
        budget: EvalBudget,
        expr_has_nat: bool,
        fallback_status: EvalStatus,
        fallback_steps: usize,
    ) -> (SessionEvalResult, Option<DagId>) {
        let max_work = dag_max_work(budget);
        self.dag.set_limits(max_work, budget.max_nat_expand);
        let res = self.dag.normalize_expr(expr, context);
        match res.status {
            DagStatus::Normal => {
                let steps = usize::try_from(res.steps).unwrap_or(usize::MAX);
                if res.expr.is_none() && res.sym_nat.is_none() && context == 0 {
                    let (sym_work, sym_bits) = (max_work.min(16_384), budget.max_pow_bits);
                    if let Some((sym, work)) = self.try_symbolic_closed(expr, expr_has_nat, sym_work, sym_bits) {
                        let sn = sym.is_church().then(|| sym.count().value(sym_bits).map(SymNat::from_biguint)).flatten();
                        return (SessionEvalResult::symbolic(sn, Some(sym), work), Some(res.root));
                    }
                }
                (SessionEvalResult::normal(res.expr, res.sym_nat, steps), Some(res.root))
            }
            DagStatus::Cycle => (SessionEvalResult::cycle(fallback_steps), None),
            DagStatus::WorkLimit | DagStatus::ExpandLimit => {
                if context == 0 {
                    let (sym_work, sym_bits) = (max_work.min(16_384), budget.max_pow_bits);
                    if let Some((sym, work)) = self.try_symbolic_closed(expr, expr_has_nat, sym_work, sym_bits) {
                        let sn = sym.is_church().then(|| sym.count().value(sym_bits).map(SymNat::from_biguint)).flatten();
                        return (SessionEvalResult::symbolic(sn, Some(sym), work), None);
                    }
                }
                let status = if res.status == DagStatus::ExpandLimit { EvalStatus::ExpandLimit } else { fallback_status };
                (SessionEvalResult::limit(status, fallback_steps), None)
            }
        }
    }

    fn try_symbolic_closed(&mut self, expr: &Expr, expr_has_nat: bool, sym_work: usize, sym_bits: u64) -> Option<(Symbol, usize)> {
        if !expr_has_nat {
            self.limb.symbolic_tree(&self.tree_buf, GrammarBudget { work: sym_work, bits: sym_bits })
        } else if nats_fit_symbolic(expr) {
            eval_closed_symbol_with_engine(&mut self.limb, expr, sym_work, sym_bits).ok().flatten()
        } else {
            None
        }
    }

    /// Decode and evaluate an `EID` using the `O(1)` `eid % 3 == 2` fast lane at `context == 0`,
    /// falling back to `decode_eid_u64_fast` / `decode_eid` and [`Self::eval_expr_fast`].
    pub fn eval_eid_fast(
        &mut self,
        eid: &BigUint,
        context: u64,
        budget: EvalBudget,
    ) -> Result<SessionEvalResult, CodecError> {
        if context == 0 {
            if let Some(n) = eid.to_u64() {
                if n % 3 == 2 {
                    return Ok(fast_nat_result(BigUint::from(n / 3), budget));
                }
                let expr = decode_eid_u64_fast(n, 0)?;
                return Ok(self.eval_expr_fast(&expr, 0, budget));
            }
            if is_mod3_eq2(eid) {
                return Ok(fast_nat_result(eid / 3u32, budget));
            }
            let expr = decode_eid(eid, 0)?;
            return Ok(self.eval_expr_fast(&expr, 0, budget));
        }
        let expr = if let Some(n) = eid.to_u64() {
            decode_eid_u64_fast(n, context)?
        } else {
            decode_eid(eid, context)?
        };
        Ok(self.eval_expr_fast(&expr, context, budget))
    }

    /// Evaluate `expr` at binder depth `context`, escalating closed `Nat`-free open/cycle outcomes
    /// through `limb_prove::tree::prove_tree` (and demand normalization) to promote formally
    /// certified divergence to [`EvalStatus::NonTerminating`] (never promoting uncertified
    /// heuristic cycles) or certified normal forms to [`EvalStatus::NormalForm`].
    pub fn prove_expr_if_open(
        &mut self,
        expr: &Expr,
        context: u64,
        budget: EvalBudget,
    ) -> SessionEvalResult {
        let res = self.eval_expr_fast(expr, context, budget);
        if context != 0
            || has_nat(expr)
            || !matches!(
                res.status,
                EvalStatus::StepLimit | EvalStatus::NodeLimit | EvalStatus::Cycle
            )
        {
            return res;
        }
        if !fill_limb_tree(expr, &mut self.tree_buf) {
            return res;
        }
        let opts = TreeProveOpts {
            max_steps: (budget.max_steps as u64).max(4_096),
            max_nodes: (budget.max_nodes as u64).max(100_000),
            grammar_bits: budget.max_pow_bits.max(65_536),
            deep: false,
            ..TreeProveOpts::default()
        };
        let prover = self.prover.get_or_insert_with(TreeProver::new);
        match prover.prove(&self.tree_buf, &opts) {
            TreeProof::Divergent { .. } => SessionEvalResult {
                status: EvalStatus::NonTerminating, is_cycle: res.is_cycle,
                expr: None, sym_nat: None, symbol: None, steps: res.steps,
            },
            TreeProof::Normal { steps, nf_tree, .. } => SessionEvalResult::normal(
                Some(limb_nodes_to_pimp(&nf_tree)), None, usize::try_from(steps).unwrap_or(usize::MAX),
            ),
            TreeProof::NormalSymbolic { symbol, work } => {
                let sn = symbol.is_church()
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

    /// Read any [`Expr`] as an exact [`SymNat`] via `O(1)` direct `Nat` or [`DagEngine::eval_id_as_sym_nat`].
    pub fn eval_expr_as_sym_nat(
        &mut self,
        expr: &Expr,
        context: u64,
        budget: EvalBudget,
    ) -> Option<SymNat> {
        if expr.nodes.len() == 1 && expr.nodes[0].k == 0 {
            if let NodeKind::Nat(c) = &expr.nodes[0].kind {
                return Some(SymNat::from_biguint(c.clone()));
            }
        }
        self.dag.set_limits(dag_max_work(budget), budget.max_nat_expand);
        self.dag.reset();
        let root = self.dag.from_expr(expr, context)?;
        self.dag.eval_id_as_sym_nat(root)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use pimp_codec::encode_eid;

    #[test]
    fn session_eval_lid_eid_fast_lane_and_cycles() {
        let mut session = EvalSession::default();
        let budget = EvalBudget::default();

        // Direct Limb LID evaluation (100% Limb path).
        let lim = Limits { context: 0, steps: 1_000, nodes: 1_024 };
        assert_eq!(session.eval_lid(&Rank::from(441u64), lim).unwrap().status, Status::Cycle);

        // O(1) eid % 3 == 2 fast lane (small u64 and huge BigUint).
        let r2 = session.eval_eid_fast(&BigUint::from(2u32), 0, budget).unwrap();
        assert_eq!((r2.status, r2.is_cycle, r2.sym_nat, r2.steps), (EvalStatus::NormalForm, false, Some(SymNat::zero()), 0));
        let huge = BigUint::from(10u32).pow(40);
        let rh = session.eval_eid_fast(&(&huge * 3u32 + 2u32), 0, budget).unwrap();
        assert_eq!((rh.status, rh.sym_nat, rh.steps), (EvalStatus::NormalForm, Some(SymNat::from_biguint(huge)), 0));

        // Pure lambda beta reduction via Limb (EID 1 = (λv0. v0) (λv0. v0) -> EID 0).
        let r1 = session.eval_eid_fast(&BigUint::from(1u32), 0, budget).unwrap();
        assert_eq!((r1.status, r1.is_cycle, r1.steps), (EvalStatus::NormalForm, false, 1));
        assert_eq!(encode_eid(r1.expr.as_ref().unwrap(), 0).unwrap(), BigUint::from(0u32));

        // Pure lambda cycle caught in O(1) via Limb.
        let omega = Expr {
            nodes: vec![
                Node { k: 0, kind: NodeKind::App { right: 4 } },
                Node { k: 1, kind: NodeKind::App { right: 3 } },
                Node { k: 0, kind: NodeKind::Var(0) }, Node { k: 0, kind: NodeKind::Var(0) },
                Node { k: 1, kind: NodeKind::App { right: 6 } },
                Node { k: 0, kind: NodeKind::Var(0) }, Node { k: 0, kind: NodeKind::Var(0) },
            ],
        };
        let r_om = session.eval_expr_fast(&omega, 0, budget);
        assert_eq!((r_om.status, r_om.is_cycle), (EvalStatus::Cycle, true));
        let r_om_proved = session.prove_expr_if_open(&omega, 0, budget);
        assert_eq!((r_om_proved.status, r_om_proved.is_cycle), (EvalStatus::NonTerminating, true));

        // Nat-bearing reduction via DagEngine (EID 7 = 0 I -> I, reads as 1).
        let r7 = session.eval_eid_fast(&BigUint::from(7u32), 0, budget).unwrap();
        assert_eq!((r7.status, r7.is_cycle), (EvalStatus::NormalForm, false));
        assert_eq!(session.eval_expr_as_sym_nat(r7.expr.as_ref().unwrap(), 0, budget), Some(SymNat::one()));

        // Giant pure-lambda symbolic escalation (LID 49893849 = N(2^(2^50331648))).
        let mut limb_nodes = Vec::new();
        Rank::from(49_893_849u64).decode(0, &mut limb_nodes).unwrap();
        let tower_expr = limb_nodes_to_pimp(&limb_nodes);
        let r_tower = session.eval_expr_fast(&tower_expr, 0, EvalBudget { max_steps: 256, max_nodes: 256, ..budget });
        assert_eq!((r_tower.status, r_tower.is_cycle), (EvalStatus::NormalForm, false));
        assert_eq!(r_tower.symbol.as_ref().map(Symbol::label).as_deref(), Some("N(2^(2^50331648))"));
    }

    #[test]
    fn pure_church_readable_matches_dag_readout_exhaustively() {
        let (mut session, budget) = (EvalSession::default(), EvalBudget::default());
        for ctx in [0u64, 1u64] {
            for n in 0u64..1_000 {
                let expr = decode_eid_u64_fast(n, ctx).unwrap();
                if has_nat(&expr) { continue; }
                let res = session.eval_expr_fast(&expr, ctx, budget);
                if res.status == EvalStatus::NormalForm {
                    if let Some(nf) = res.expr.as_ref() {
                        assert_eq!(is_pure_church_readable(nf, ctx), session.eval_expr_as_sym_nat(nf, ctx, budget).is_some(), "mismatch at ctx={ctx}, eid={n}");
                    }
                }
            }
        }
    }
}
