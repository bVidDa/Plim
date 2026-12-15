//! Live `Limb v0.7.0` partial-evaluation and symbolic-tower bridge over `&[limb_codec::Node]`.
//!
//! Operates directly on preorder `limb_codec::Node` tapes (zero `LID` roundtrip overhead),
//! lifting `Nat(c)` leaves into temporary free variables so `Limb` eliminates higher-order
//! plumbing around opaque `PID`s and arbitrarily large `Nat`s without unfolding any literal.
//! Zero floating-point arithmetic (`0` floats). `wasm32`-clean.

use limb_codec::{DagTerm, Limits, Rank, Status};
use limb_eval::grammar::Budget;
use limb_eval::Engine;
use num_bigint::BigUint;
use pimp_codec::{
    limb_nodes_to_pimp, pimp_to_limb_nodes, substitute_abstracted_nats, Expr, InteropError,
    NatToLimb, Node, NodeKind,
};

/// Upper bound on unfolded AST nodes when materializing a shared `Limb` DAG normal form
/// back into an unshared preorder `Expr`.
const MAX_DAG_UNFOLD_NODES: u64 = 1_048_576;

/// Execution statistics from [`partial_eval_with_limb`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PartialEvalStats {
    pub limb_status: Status,
    pub limb_steps: u64,
    pub abstracted_nats: usize,
    pub input_nodes: usize,
    pub output_nodes: usize,
}

/// Symbolic normal-form summary produced by `Limb`'s symbolic tower engine.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SymbolicTowerResult {
    pub is_church: bool,
    pub label: String,
    pub value_exact: Option<BigUint>,
    pub mod_7: u64,
    pub mod_1000: u64,
    pub work: usize,
}

/// Abstract all `Nat(c)` leaves of `expr` into fresh free variables `context..context + k`,
/// preserving opaque `PID` free variables `0..context` untouched.
fn abstract_nats_to_limb(
    expr: &Expr,
    context: u64,
) -> Result<(Vec<limb_codec::Node>, Vec<BigUint>, u64), InteropError> {
    let mut nat_table = Vec::new();
    let mut strategy = NatToLimb::AbstractAsFree {
        nat_table: &mut nat_table,
        base_level: context,
    };
    let limb_nodes = pimp_to_limb_nodes(expr, context, &mut strategy)?;
    let extra = u64::try_from(nat_table.len()).map_err(|_| InteropError::DepthOverflow)?;
    let limb_context = context
        .checked_add(extra)
        .ok_or(InteropError::DepthOverflow)?;
    Ok((limb_nodes, nat_table, limb_context))
}

/// Restore abstracted `Nat(c)` leaves into `expr` (avoiding cloning when `nat_table` is empty).
fn restore_abstracted_nats(expr: Expr, context: u64, nat_table: &[BigUint]) -> Expr {
    if nat_table.is_empty() {
        expr
    } else {
        substitute_abstracted_nats(&expr, context, nat_table)
    }
}

/// Returns `true` if `expr` contains a pure-lambda beta redex (`(λ...) arg`),
/// i.e. any `App` whose left child has `k > 0`.
///
/// Runs in `O(N)` with zero allocations so callers can skip `Limb` when already normal.
#[inline]
#[must_use]
pub fn has_beta_redex(expr: &Expr) -> bool {
    expr.nodes
        .windows(2)
        .any(|w| matches!(w[0].kind, NodeKind::App { .. }) && w[1].k > 0)
}

/// Partially evaluate `expr` at binder depth `context` using a reusable `Limb` [`Engine`]
/// directly on `&[limb_codec::Node]`.
///
/// All `Nat(c)` leaves are abstracted as opaque free variables above `0..context`, so `Limb`
/// erases closures, currying, and dead code around opaque `PID`s and giant `Nat` literals
/// without unfolding any `Nat`. If `Limb` stops before reaching `Status::Normal` (e.g.
/// step/node budget exhaustion or cycle), the original `expr` is returned alongside the
/// reported [`PartialEvalStats`].
pub fn partial_eval_with_engine(
    engine: &mut Engine,
    expr: &Expr,
    context: u64,
    max_steps: u64,
    max_nodes: u64,
) -> Result<(Expr, PartialEvalStats), InteropError> {
    let (limb_nodes, nat_table, limb_context) = abstract_nats_to_limb(expr, context)?;
    let input_nodes = limb_nodes.len();
    let abstracted_nats = nat_table.len();
    if !has_beta_redex(expr) {
        let limb_status = if (input_nodes as u64) > max_nodes {
            Status::Nodes
        } else {
            Status::Normal
        };
        return Ok((
            expr.clone(),
            PartialEvalStats {
                limb_status,
                limb_steps: 0,
                abstracted_nats,
                input_nodes,
                output_nodes: input_nodes,
            },
        ));
    }

    let mut out = Vec::new();
    let limits = Limits {
        context: limb_context,
        steps: max_steps,
        nodes: max_nodes,
    };
    let (limb_status, limb_steps) = engine
        .normalize_tree(&limb_nodes, limits, &mut out)
        .ok_or(InteropError::DepthOverflow)?;

    let result_expr = if limb_status == Status::Normal {
        let pimp_out = limb_nodes_to_pimp(&out);
        restore_abstracted_nats(pimp_out, context, &nat_table)
    } else {
        expr.clone()
    };
    let output_nodes = result_expr.nodes.len();

    Ok((
        result_expr,
        PartialEvalStats {
            limb_status,
            limb_steps,
            abstracted_nats,
            input_nodes,
            output_nodes,
        },
    ))
}

/// Partially evaluate `expr` at binder depth `context` using a fresh `Limb` [`Engine`].
pub fn partial_eval_with_limb(
    expr: &Expr,
    context: u64,
    max_steps: u64,
    max_nodes: u64,
) -> Result<(Expr, PartialEvalStats), InteropError> {
    let mut engine = Engine::default();
    partial_eval_with_engine(&mut engine, expr, context, max_steps, max_nodes)
}

/// Iteratively unfold a topologically ordered `DagTerm` slice (0-based De Bruijn indices,
/// root at last element) into a preorder Pimp [`Expr`] (De Bruijn levels).
fn dag_terms_to_expr(terms: &[DagTerm], context: u64, max_nodes: u64) -> Option<Expr> {
    if terms.is_empty() || max_nodes == 0 {
        return None;
    }
    let root = u32::try_from(terms.len() - 1).ok()?;
    enum Frame {
        Visit { id: u32, depth: u64 },
        PatchRight { app_idx: usize },
    }
    let mut nodes: Vec<Node> = Vec::new();
    let mut stack = vec![Frame::Visit {
        id: root,
        depth: context,
    }];
    while let Some(frame) = stack.pop() {
        match frame {
            Frame::PatchRight { app_idx } => {
                let right_idx = nodes.len();
                if let NodeKind::App { right } = &mut nodes[app_idx].kind {
                    *right = right_idx;
                }
            }
            Frame::Visit { mut id, depth } => {
                if (nodes.len() as u64) >= max_nodes {
                    return None;
                }
                let mut k = 0u64;
                while let DagTerm::Lam(body) = *terms.get(id as usize)? {
                    k = k.checked_add(1)?;
                    id = body;
                }
                let d_in = depth.checked_add(k)?;
                match *terms.get(id as usize)? {
                    DagTerm::Var(idx) => {
                        let level = d_in.checked_sub(u64::from(idx))?.checked_sub(1)?;
                        nodes.push(Node {
                            k,
                            kind: NodeKind::Var(level),
                        });
                    }
                    DagTerm::App(l, r) => {
                        let app_idx = nodes.len();
                        nodes.push(Node {
                            k,
                            kind: NodeKind::App { right: 0 },
                        });
                        stack.push(Frame::Visit { id: r, depth: d_in });
                        stack.push(Frame::PatchRight { app_idx });
                        stack.push(Frame::Visit { id: l, depth: d_in });
                    }
                    DagTerm::Lam(_) => unreachable!(),
                }
            }
        }
    }
    Some(Expr { nodes })
}

/// Partially evaluate `expr` at binder depth `context` using a reusable `Limb` [`Engine`]'s
/// hash-consed DAG normalizer (`normalize_dag_tree`) to avoid intermediate tree blowup.
///
/// Returns `Ok(Some((normal_expr, work, steps)))` on success, or `Ok(None)` if `Limb`'s DAG
/// budget is exhausted, reentry is detected, or the unfolded normal form exceeds the
/// materialization node cap.
pub fn partial_eval_dag_with_engine(
    engine: &mut Engine,
    expr: &Expr,
    context: u64,
    max_work: usize,
) -> Result<Option<(Expr, usize, u64)>, InteropError> {
    let (limb_nodes, nat_table, limb_context) = abstract_nats_to_limb(expr, context)?;
    if !has_beta_redex(expr) {
        if (limb_nodes.len() as u64) > MAX_DAG_UNFOLD_NODES {
            return Ok(None);
        }
        return Ok(Some((expr.clone(), 0, 0)));
    }

    let Some(form) = engine.normalize_dag_tree(&limb_nodes, limb_context, max_work) else {
        return Ok(None);
    };
    if form.nodes > MAX_DAG_UNFOLD_NODES {
        return Ok(None);
    }
    let Some(raw_expr) = dag_terms_to_expr(&form.terms, limb_context, MAX_DAG_UNFOLD_NODES) else {
        return Ok(None);
    };
    let result_expr = restore_abstracted_nats(raw_expr, context, &nat_table);
    Ok(Some((result_expr, form.work, form.steps)))
}

/// Partially evaluate `expr` at binder depth `context` using a fresh `Limb` [`Engine`] DAG normalizer.
pub fn partial_eval_dag_with_limb(
    expr: &Expr,
    context: u64,
    max_work: usize,
) -> Result<Option<(Expr, usize, u64)>, InteropError> {
    let mut engine = Engine::default();
    partial_eval_dag_with_engine(&mut engine, expr, context, max_work)
}

/// Evaluate a closed Pimp `expr` (`context = 0`) using a reusable `Limb` [`Engine`]'s
/// symbolic tower analyzer (`symbolic_tree`) after translating `Nat(c)` leaves via
/// `NatToLimb::BalancedBinary`.
pub fn eval_closed_symbolic_with_engine(
    engine: &mut Engine,
    expr: &Expr,
    max_work: usize,
    max_bits: u64,
) -> Result<Option<SymbolicTowerResult>, InteropError> {
    let mut strategy = NatToLimb::BalancedBinary;
    let limb_nodes = pimp_to_limb_nodes(expr, 0, &mut strategy)?;

    let budget = Budget {
        work: max_work,
        bits: max_bits,
    };
    let Some((sym, work)) = engine.symbolic_tree(&limb_nodes, budget) else {
        return Ok(None);
    };
    let count = sym.count();
    Ok(Some(SymbolicTowerResult {
        is_church: sym.is_church(),
        label: sym.label(),
        value_exact: count.value(max_bits),
        mod_7: count.modulo(7).map_or(0, u64::from),
        mod_1000: count.modulo(1000).map_or(0, u64::from),
        work,
    }))
}

/// Evaluate a closed Pimp `expr` (`context = 0`) using a fresh `Limb` [`Engine`] symbolic analyzer.
pub fn eval_closed_symbolic_with_limb(
    expr: &Expr,
    max_work: usize,
    max_bits: u64,
) -> Result<Option<SymbolicTowerResult>, InteropError> {
    let mut engine = Engine::default();
    eval_closed_symbolic_with_engine(&mut engine, expr, max_work, max_bits)
}

/// Decode a closed `Limb` `LID` into a Pimp [`Expr`] and analyze it through
/// [`eval_closed_symbolic_with_limb`], verifying lossless `LID -> Expr -> Limb::symbolic_tree`
/// interoperability.
pub fn eval_lid_symbolic(
    lid: &BigUint,
    max_work: usize,
    max_bits: u64,
) -> Option<SymbolicTowerResult> {
    let rank = Rank::from(lid.clone());
    let mut limb_nodes = Vec::new();
    rank.decode(0, &mut limb_nodes)?;
    let pimp_expr = limb_nodes_to_pimp(&limb_nodes);
    eval_closed_symbolic_with_limb(&pimp_expr, max_work, max_bits)
        .ok()
        .flatten()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::term::Term;

    fn lam(body: Term) -> Term {
        Term::Lam(Box::new(body))
    }

    fn app(f: Term, x: Term) -> Term {
        Term::App(Box::new(f), Box::new(x))
    }

    #[test]
    fn partial_eval_erases_plumbing_around_opaque_pid_and_giant_nat() {
        let huge = BigUint::from(10u32).pow(30);
        let n42 = BigUint::from(42u32);
        // context = 1 => Var(0) at top level is opaque PID P0.
        let p0 = Term::Var(0);
        let target_term = app(app(p0, Term::Nat(huge.clone())), Term::Nat(n42));
        let target_expr = target_term.to_expr(1).unwrap();

        let id = lam(Term::Var(0));
        let twice = lam(lam(app(Term::Var(1), app(Term::Var(1), Term::Var(0)))));
        let wrapped = app(app(twice, id), target_term);
        let wrapped_expr = wrapped.to_expr(1).unwrap();

        let (reduced, stats) = partial_eval_with_limb(&wrapped_expr, 1, 1024, 4096).unwrap();
        assert_eq!(stats.limb_status, Status::Normal);
        assert!(stats.limb_steps >= 3);
        assert_eq!(stats.abstracted_nats, 2);
        assert_eq!(stats.output_nodes, target_expr.nodes.len());
        assert_eq!(reduced, target_expr);

        // Shared DAG partial evaluation yields the exact same normal form.
        let (dag_reduced, work, steps) = partial_eval_dag_with_limb(&wrapped_expr, 1, 1024)
            .unwrap()
            .unwrap();
        assert_eq!(dag_reduced, target_expr);
        assert!(work > 0);
        assert_eq!(steps, stats.limb_steps);

        // Also verify bound variables above context=1 survive alongside opaque P0 and Nat(10^30).
        // λz. ((\x. x) (P0 10^30 z))  ->  λz. P0 10^30 z
        let under_lam_target = lam(app(
            app(Term::Var(1), Term::Nat(huge.clone())),
            Term::Var(0),
        ));
        let under_lam_wrapped = lam(app(
            lam(Term::Var(0)),
            app(app(Term::Var(1), Term::Nat(huge)), Term::Var(0)),
        ));
        let (reduced_lam, lam_stats) =
            partial_eval_with_limb(&under_lam_wrapped.to_expr(1).unwrap(), 1, 1024, 4096).unwrap();
        assert_eq!(lam_stats.limb_status, Status::Normal);
        assert_eq!(reduced_lam, under_lam_target.to_expr(1).unwrap());

        let (dag_lam, _, _) =
            partial_eval_dag_with_limb(&under_lam_wrapped.to_expr(1).unwrap(), 1, 1024)
                .unwrap()
                .unwrap();
        assert_eq!(dag_lam, under_lam_target.to_expr(1).unwrap());
    }

    #[test]
    fn partial_eval_handles_cycle_without_corrupting_expr() {
        let omega_half = lam(app(Term::Var(0), Term::Var(0)));
        let omega = app(omega_half.clone(), omega_half).to_expr(0).unwrap();
        let (out, stats) = partial_eval_with_limb(&omega, 0, 128, 1024).unwrap();
        assert_eq!(stats.limb_status, Status::Cycle);
        assert_eq!(out, omega);
        assert_eq!(partial_eval_dag_with_limb(&omega, 0, 1024).unwrap(), None);
    }

    #[test]
    fn eval_lid_symbolic_49893849_golden_tower() {
        let res = eval_lid_symbolic(&BigUint::from(49_893_849u64), 8192, 65_536).unwrap();
        assert!(res.is_church);
        assert_eq!(res.label, "N(2^(2^50331648))");
        assert_eq!(res.value_exact, None);
        assert_eq!(res.mod_7, 2);
        assert!(res.work > 0);
    }

    #[test]
    fn eval_closed_symbolic_balanced_binary_add_10e20() {
        // add = λa b f x. a f (b f x)
        let add = lam(lam(lam(lam(app(
            app(Term::Var(3), Term::Var(1)),
            app(app(Term::Var(2), Term::Var(1)), Term::Var(0)),
        )))));
        let big = BigUint::from(10u32).pow(20);
        let n42 = BigUint::from(42u32);
        let expr = app(app(add, Term::Nat(big.clone())), Term::Nat(n42.clone()))
            .to_expr(0)
            .unwrap();

        let expected = &big + &n42;
        let res = eval_closed_symbolic_with_limb(&expr, 8192, 65_536)
            .unwrap()
            .unwrap();
        assert!(res.is_church);
        assert_eq!(res.value_exact, Some(expected.clone()));
        assert_eq!(res.mod_7, (&expected % 7u32).try_into().unwrap());
        assert_eq!(res.mod_1000, 42);
    }

    #[test]
    fn has_beta_redex_and_reusable_engine_variants() {
        let p0 = Term::Var(0);
        let normal = app(app(p0, Term::Nat(BigUint::from(7u32))), Term::Nat(BigUint::from(9u32)))
            .to_expr(1)
            .unwrap();
        assert!(!has_beta_redex(&normal));

        let redex = app(lam(Term::Var(0)), Term::Var(0)).to_expr(1).unwrap();
        assert!(has_beta_redex(&redex));

        let mut engine = Engine::default();
        let (out_n, st_n) = partial_eval_with_engine(&mut engine, &normal, 1, 64, 64).unwrap();
        assert_eq!((out_n, st_n.limb_status, st_n.limb_steps), (normal.clone(), Status::Normal, 0));
        let (out_r, st_r) = partial_eval_with_engine(&mut engine, &redex, 1, 64, 64).unwrap();
        assert_eq!((st_r.limb_status, st_r.limb_steps), (Status::Normal, 1));
        assert_eq!(out_r, Term::Var(0).to_expr(1).unwrap());
        assert_eq!(
            partial_eval_dag_with_engine(&mut engine, &normal, 1, 64).unwrap(),
            Some((normal, 0, 0))
        );
    }
}
