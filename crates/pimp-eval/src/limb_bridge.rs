//! Live `Limb v0.8.0+` partial-evaluation and symbolic-tower bridge over `&[limb_codec::Node]`.
//!
//! Operates directly on preorder `limb_codec::Node` tapes (zero `LID` roundtrip overhead),
//! lifting canonical Curry `Y` combinators and `Nat(c)` leaves into temporary free variables so
//! `Limb` eliminates higher-order plumbing around opaque `PID`s, `while` loops, and giant `Nat`s
//! without unrolling `Y` or unfolding any literal. Zero floats (`0` floats). `wasm32`-clean.

use limb_codec::{DagTerm, Limits, Rank, Status};
use limb_eval::grammar::Budget;
use limb_eval::Engine;
use num_bigint::BigUint;
use pimp_codec::{
    limb_nodes_to_pimp, pimp_to_limb_nodes, substitute_abstracted_nats, Expr, InteropError,
    NatToLimb, Node, NodeKind,
};

/// Upper bound on unfolded AST nodes when materializing a shared `Limb` DAG normal form.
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
    pub size_rank: String,
    pub value_exact: Option<BigUint>,
    pub mod_7: Option<u64>,
    pub mod_1000: Option<u64>,
    pub work: usize,
}

#[inline]
fn patch_right(nodes: &mut [Node], app_idx: usize) {
    let next = nodes.len();
    if let NodeKind::App { right } = &mut nodes[app_idx].kind {
        *right = next;
    }
}

/// Match one 5-node half `λx. f (x x)` of Curry `Y` at `nodes[base..base + 5]`.
#[inline]
fn is_y_half(nodes: &[Node], base: usize, f_lvl: u64, x_lvl: u64) -> bool {
    matches!(
        &nodes[base..base + 5],
        [
            Node { k: 1, kind: NodeKind::App { right: r1 } },
            Node { k: 0, kind: NodeKind::Var(vf) },
            Node { k: 0, kind: NodeKind::App { right: r2 } },
            Node { k: 0, kind: NodeKind::Var(vx1) },
            Node { k: 0, kind: NodeKind::Var(vx2) },
        ] if *r1 == base + 2 && *r2 == base + 4 && *vf == f_lvl && *vx1 == x_lvl && *vx2 == x_lvl
    )
}

/// Returns `Some(k_outer - 1)` when `nodes[idx..idx + 11]` is `λ^{k_outer - 1}. Y`
/// at `entry_depth`, verifying exact `f_lvl`, `x_lvl`, and `App.right` jump pointers.
#[must_use]
pub fn is_curry_y_at(nodes: &[Node], idx: usize, entry_depth: u64) -> Option<u64> {
    if idx.checked_add(11)? > nodes.len() { return None; }
    let Node { k, kind: NodeKind::App { right } } = nodes[idx] else { return None };
    if k == 0 || right != idx + 6 { return None; }
    let outer_k = k - 1;
    let f_lvl = entry_depth.checked_add(outer_k)?;
    let x_lvl = f_lvl.checked_add(1)?;
    (is_y_half(nodes, idx + 1, f_lvl, x_lvl) && is_y_half(nodes, idx + 6, f_lvl, x_lvl))
        .then_some(outer_k)
}

/// Append `λ^{outer_k}. Y` (11 preorder `Node`s) at `entry_depth` to `out`.
fn push_curry_y(outer_k: u64, entry_depth: u64, out: &mut Vec<Node>) -> Result<(), InteropError> {
    let f = entry_depth.checked_add(outer_k).ok_or(InteropError::DepthOverflow)?;
    let x = f.checked_add(1).ok_or(InteropError::DepthOverflow)?;
    let k_root = outer_k.checked_add(1).ok_or(InteropError::DepthOverflow)?;
    let b = out.len();
    out.push(Node { k: k_root, kind: NodeKind::App { right: b + 6 } });
    for off in [b + 1, b + 6] {
        out.extend([
            Node { k: 1, kind: NodeKind::App { right: off + 2 } },
            Node { k: 0, kind: NodeKind::Var(f) },
            Node { k: 0, kind: NodeKind::App { right: off + 4 } },
            Node { k: 0, kind: NodeKind::Var(x) },
            Node { k: 0, kind: NodeKind::Var(x) },
        ]);
    }
    Ok(())
}

/// Build the canonical 11-node Curry `Y` combinator `λf. (λx. f (x x)) (λx. f (x x))`
/// at binder depth `depth`.
#[must_use]
pub fn curry_y_expr(depth: u64) -> Expr {
    let mut nodes = Vec::with_capacity(11);
    push_curry_y(0, depth, &mut nodes).expect("curry_y_expr depth overflow");
    Expr { nodes }
}

fn has_curry_y(nodes: &[Node], context: u64) -> Result<bool, InteropError> {
    if nodes.len() < 11 { return Ok(false); }
    let (mut depths, mut idx, mut d) = (Vec::new(), 0usize, context);
    while idx < nodes.len() {
        if is_curry_y_at(nodes, idx, d).is_some() { return Ok(true); }
        let node = &nodes[idx];
        let d_in = d.checked_add(node.k).ok_or(InteropError::DepthOverflow)?;
        idx += 1;
        if matches!(node.kind, NodeKind::App { .. }) { depths.push(d_in); d = d_in; }
        else if let Some(pd) = depths.pop() { d = pd; }
        else { break; }
    }
    Ok(false)
}

/// Abstract every canonical Curry `Y` subtree into free `Var(context)`, shifting original
/// levels `>= context` up by `1`. Returns `Ok(None)` without cloning if no `Y` is present.
fn abstract_curry_y(expr: &Expr, context: u64) -> Result<Option<Expr>, InteropError> {
    if !has_curry_y(&expr.nodes, context)? { return Ok(None); }
    let (mut out, mut pending, mut idx, mut d) =
        (Vec::with_capacity(expr.nodes.len()), Vec::new(), 0usize, context);
    while idx < expr.nodes.len() {
        if let Some(outer_k) = is_curry_y_at(&expr.nodes, idx, d) {
            out.push(Node { k: outer_k, kind: NodeKind::Var(context) });
            idx += 11;
        } else {
            let node = &expr.nodes[idx];
            let d_in = d.checked_add(node.k).ok_or(InteropError::DepthOverflow)?;
            idx += 1;
            match &node.kind {
                NodeKind::App { .. } => {
                    pending.push((out.len(), d_in));
                    out.push(Node { k: node.k, kind: NodeKind::App { right: 0 } });
                    d = d_in;
                    continue;
                }
                NodeKind::Var(v) => {
                    let lvl = if *v >= context {
                        v.checked_add(1).ok_or(InteropError::DepthOverflow)?
                    } else { *v };
                    out.push(Node { k: node.k, kind: NodeKind::Var(lvl) });
                }
                NodeKind::Nat(c) => out.push(Node { k: node.k, kind: NodeKind::Nat(c.clone()) }),
            }
        }
        if let Some((app_idx, pd)) = pending.pop() { patch_right(&mut out, app_idx); d = pd; }
        else { break; }
    }
    if idx < expr.nodes.len() { out.extend_from_slice(&expr.nodes[idx..]); }
    Ok(Some(Expr { nodes: out }))
}

/// Restore `Var(context)` back to canonical Curry `Y` at each local depth, shifting levels
/// `> context` down by `1` and patching `App.right` jump pointers.
fn restore_curry_y(expr: &Expr, context: u64) -> Result<Expr, InteropError> {
    let mut out = Vec::with_capacity(expr.nodes.len());
    let (mut pending, mut d) = (Vec::new(), context);
    for node in &expr.nodes {
        match &node.kind {
            NodeKind::App { .. } => {
                let d_in = d.checked_add(node.k).ok_or(InteropError::DepthOverflow)?;
                pending.push((out.len(), d_in));
                out.push(Node { k: node.k, kind: NodeKind::App { right: 0 } });
                d = d_in;
                continue;
            }
            NodeKind::Var(v) if *v == context => push_curry_y(node.k, d, &mut out)?,
            NodeKind::Var(v) => {
                let lvl = if *v > context { *v - 1 } else { *v };
                out.push(Node { k: node.k, kind: NodeKind::Var(lvl) });
            }
            NodeKind::Nat(c) => out.push(Node { k: node.k, kind: NodeKind::Nat(c.clone()) }),
        }
        if let Some((app_idx, pd)) = pending.pop() { patch_right(&mut out, app_idx); d = pd; }
    }
    Ok(Expr { nodes: out })
}

struct LimbPrep {
    limb_nodes: Vec<limb_codec::Node>,
    nat_table: Vec<BigUint>,
    nat_base: u64,
    limb_context: u64,
    has_y: bool,
    has_redex: bool,
}

/// Abstract canonical Curry `Y` subtrees (at `context`, if present) and `Nat(c)` leaves
/// (at `context + y_flag`) into fresh free variables, keeping `0..context` opaque.
fn prepare_for_limb(expr: &Expr, context: u64) -> Result<LimbPrep, InteropError> {
    let abs_y = abstract_curry_y(expr, context)?;
    let has_y = abs_y.is_some();
    let work = abs_y.as_ref().unwrap_or(expr);
    let nat_base = context.checked_add(u64::from(has_y)).ok_or(InteropError::DepthOverflow)?;
    let mut nat_table = Vec::new();
    let mut strat = NatToLimb::AbstractAsFree { nat_table: &mut nat_table, base_level: nat_base };
    let limb_nodes = pimp_to_limb_nodes(work, nat_base, &mut strat)?;
    let extra = u64::try_from(nat_table.len()).map_err(|_| InteropError::DepthOverflow)?;
    let limb_context = nat_base.checked_add(extra).ok_or(InteropError::DepthOverflow)?;
    let has_redex = has_beta_redex(work);
    Ok(LimbPrep { limb_nodes, nat_table, nat_base, limb_context, has_y, has_redex })
}

/// Restore abstracted `Nat(c)` leaves and (when abstracted) canonical Curry `Y` subtrees.
fn restore_from_limb(expr: Expr, context: u64, prep: &LimbPrep) -> Result<Expr, InteropError> {
    let with_nats = if prep.nat_table.is_empty() { expr } else {
        substitute_abstracted_nats(&expr, prep.nat_base, &prep.nat_table)
    };
    if prep.has_y { restore_curry_y(&with_nats, context) } else { Ok(with_nats) }
}

/// Returns `true` if `expr` contains a pure-lambda beta redex (`(λ...) arg`),
/// i.e. any `App` whose left child has `k > 0`.
#[inline]
#[must_use]
pub fn has_beta_redex(expr: &Expr) -> bool {
    expr.nodes.windows(2).any(|w| matches!(w[0].kind, NodeKind::App { .. }) && w[1].k > 0)
}

/// Partially evaluate `expr` at binder depth `context` using a reusable `Limb` [`Engine`]
/// directly on `&[limb_codec::Node]`.
///
/// Canonical Curry `Y` combinators and `Nat(c)` leaves are abstracted as opaque free variables
/// above `0..context`, so `Limb` erases closures, currying, and dead code without unrolling `Y`
/// or unfolding any `Nat`. If `Limb` stops before `Status::Normal`, the original `expr` is returned.
pub fn partial_eval_with_engine(
    engine: &mut Engine, expr: &Expr, context: u64, max_steps: u64, max_nodes: u64,
) -> Result<(Expr, PartialEvalStats), InteropError> {
    let prep = prepare_for_limb(expr, context)?;
    let (input_nodes, abstracted_nats) = (prep.limb_nodes.len(), prep.nat_table.len());
    if !prep.has_redex {
        let limb_status = if (input_nodes as u64) > max_nodes { Status::Nodes } else { Status::Normal };
        return Ok((expr.clone(), PartialEvalStats {
            limb_status, limb_steps: 0, abstracted_nats, input_nodes, output_nodes: expr.nodes.len(),
        }));
    }
    let mut out = Vec::new();
    let limits = Limits { context: prep.limb_context, steps: max_steps, nodes: max_nodes };
    let (limb_status, limb_steps) = engine
        .normalize_tree(&prep.limb_nodes, limits, &mut out)
        .ok_or(InteropError::DepthOverflow)?;
    let result_expr = if limb_status == Status::Normal {
        restore_from_limb(limb_nodes_to_pimp(&out), context, &prep)?
    } else { expr.clone() };
    let output_nodes = result_expr.nodes.len();
    Ok((result_expr, PartialEvalStats {
        limb_status, limb_steps, abstracted_nats, input_nodes, output_nodes,
    }))
}

/// Partially evaluate `expr` at binder depth `context` using a fresh `Limb` [`Engine`].
pub fn partial_eval_with_limb(
    expr: &Expr, context: u64, max_steps: u64, max_nodes: u64,
) -> Result<(Expr, PartialEvalStats), InteropError> {
    partial_eval_with_engine(&mut Engine::default(), expr, context, max_steps, max_nodes)
}

/// Iteratively unfold a topologically ordered `DagTerm` slice (0-based De Bruijn indices,
/// root at last element) into a preorder Pimp [`Expr`] (De Bruijn levels).
fn dag_terms_to_expr(terms: &[DagTerm], context: u64, max_nodes: u64) -> Option<Expr> {
    if terms.is_empty() || max_nodes == 0 { return None; }
    enum Frame { Visit(u32, u64), PatchRight(usize) }
    let mut nodes: Vec<Node> = Vec::new();
    let mut stack = vec![Frame::Visit(u32::try_from(terms.len() - 1).ok()?, context)];
    while let Some(frame) = stack.pop() {
        match frame {
            Frame::PatchRight(app_idx) => patch_right(&mut nodes, app_idx),
            Frame::Visit(mut id, depth) => {
                if (nodes.len() as u64) >= max_nodes { return None; }
                let mut k = 0u64;
                while let DagTerm::Lam(body) = *terms.get(id as usize)? {
                    k = k.checked_add(1)?;
                    id = body;
                }
                let d_in = depth.checked_add(k)?;
                match *terms.get(id as usize)? {
                    DagTerm::Var(idx) => {
                        let lvl = d_in.checked_sub(u64::from(idx))?.checked_sub(1)?;
                        nodes.push(Node { k, kind: NodeKind::Var(lvl) });
                    }
                    DagTerm::App(l, r) => {
                        let app_idx = nodes.len();
                        nodes.push(Node { k, kind: NodeKind::App { right: 0 } });
                        stack.extend([Frame::Visit(r, d_in), Frame::PatchRight(app_idx), Frame::Visit(l, d_in)]);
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
pub fn partial_eval_dag_with_engine(
    engine: &mut Engine, expr: &Expr, context: u64, max_work: usize,
) -> Result<Option<(Expr, usize, u64)>, InteropError> {
    let prep = prepare_for_limb(expr, context)?;
    if !prep.has_redex {
        return Ok(((expr.nodes.len() as u64) <= MAX_DAG_UNFOLD_NODES).then(|| (expr.clone(), 0, 0)));
    }
    let Some(form) = engine.normalize_dag_tree(&prep.limb_nodes, prep.limb_context, max_work) else {
        return Ok(None);
    };
    if form.nodes > MAX_DAG_UNFOLD_NODES { return Ok(None); }
    let Some(raw) = dag_terms_to_expr(&form.terms, prep.limb_context, MAX_DAG_UNFOLD_NODES) else {
        return Ok(None);
    };
    Ok(Some((restore_from_limb(raw, context, &prep)?, form.work, form.steps)))
}

/// Partially evaluate `expr` at binder depth `context` using a fresh `Limb` [`Engine`] DAG normalizer.
pub fn partial_eval_dag_with_limb(
    expr: &Expr, context: u64, max_work: usize,
) -> Result<Option<(Expr, usize, u64)>, InteropError> {
    partial_eval_dag_with_engine(&mut Engine::default(), expr, context, max_work)
}

/// Evaluate a closed Pimp `expr` (`context = 0`) using a reusable `Limb` [`Engine`]'s
/// symbolic tower analyzer (`symbolic_tree`) via `NatToLimb::BalancedBinary`.
pub fn eval_closed_symbolic_with_engine(
    engine: &mut Engine, expr: &Expr, max_work: usize, max_bits: u64,
) -> Result<Option<SymbolicTowerResult>, InteropError> {
    let limb_nodes = pimp_to_limb_nodes(expr, 0, &mut NatToLimb::BalancedBinary)?;
    let Some((sym, work)) = engine.symbolic_tree(&limb_nodes, Budget { work: max_work, bits: max_bits }) else {
        return Ok(None);
    };
    let count = sym.count();
    Ok(Some(SymbolicTowerResult {
        is_church: sym.is_church(),
        label: sym.label(),
        size_rank: sym.size_rank().format_short(),
        value_exact: count.value(max_bits),
        mod_7: count.modulo(7).map(u64::from),
        mod_1000: count.modulo(1000).map(u64::from),
        work,
    }))
}

/// Evaluate a closed Pimp `expr` (`context = 0`) using a fresh `Limb` [`Engine`] symbolic analyzer.
pub fn eval_closed_symbolic_with_limb(
    expr: &Expr, max_work: usize, max_bits: u64,
) -> Result<Option<SymbolicTowerResult>, InteropError> {
    eval_closed_symbolic_with_engine(&mut Engine::default(), expr, max_work, max_bits)
}

/// Decode a closed `Limb` `LID` into a Pimp [`Expr`] and analyze it through
/// [`eval_closed_symbolic_with_limb`].
pub fn eval_lid_symbolic(
    lid: &BigUint, max_work: usize, max_bits: u64,
) -> Option<SymbolicTowerResult> {
    let mut limb_nodes = Vec::new();
    Rank::from(lid.clone()).decode(0, &mut limb_nodes)?;
    eval_closed_symbolic_with_limb(&limb_nodes_to_pimp(&limb_nodes), max_work, max_bits).ok().flatten()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::term::Term;

    fn lam(body: Term) -> Term { Term::Lam(Box::new(body)) }
    fn app(f: Term, x: Term) -> Term { Term::App(Box::new(f), Box::new(x)) }
    fn twice_id(x: Term) -> Term {
        let twice = lam(lam(app(Term::Var(1), app(Term::Var(1), Term::Var(0)))));
        app(app(twice, lam(Term::Var(0))), x)
    }
    fn curry_y_term() -> Term {
        let half = lam(app(Term::Var(1), app(Term::Var(0), Term::Var(0))));
        lam(app(half.clone(), half))
    }

    #[test]
    fn partial_eval_erases_plumbing_around_opaque_pid_and_giant_nat() {
        let huge = BigUint::from(10u32).pow(30);
        let target = app(app(Term::Var(0), Term::Nat(huge.clone())), Term::Nat(BigUint::from(42u32)));
        let target_expr = target.to_expr(1).unwrap();
        let wrapped = twice_id(target).to_expr(1).unwrap();

        let (reduced, stats) = partial_eval_with_limb(&wrapped, 1, 1024, 4096).unwrap();
        assert_eq!((stats.limb_status, stats.abstracted_nats, stats.output_nodes), (Status::Normal, 2, target_expr.nodes.len()));
        assert!(stats.limb_steps >= 3 && reduced == target_expr);
        let (dag_reduced, work, steps) = partial_eval_dag_with_limb(&wrapped, 1, 1024).unwrap().unwrap();
        assert_eq!((dag_reduced, steps), (target_expr, stats.limb_steps));
        assert!(work > 0);

        let ul_target = lam(app(app(Term::Var(1), Term::Nat(huge.clone())), Term::Var(0))).to_expr(1).unwrap();
        let ul_wrap = lam(app(lam(Term::Var(0)), app(app(Term::Var(1), Term::Nat(huge)), Term::Var(0)))).to_expr(1).unwrap();
        let (rl, ls) = partial_eval_with_limb(&ul_wrap, 1, 1024, 4096).unwrap();
        assert_eq!((ls.limb_status, rl), (Status::Normal, ul_target.clone()));
        assert_eq!(partial_eval_dag_with_limb(&ul_wrap, 1, 1024).unwrap().unwrap().0, ul_target);
    }

    #[test]
    fn curry_y_roundtrip_and_partial_eval_does_not_unroll_y() {
        let y_term = curry_y_term();
        for d in [0u64, 1, 5] {
            let y_expr = curry_y_expr(d);
            assert_eq!(y_expr, y_term.to_expr(d).unwrap());
            assert_eq!(is_curry_y_at(&y_expr.nodes, 0, d), Some(0));
        }
        // k_outer > 1: λa b. Y roundtrips cleanly through tree and DAG partial evaluation.
        let nested_y = lam(lam(y_term.clone())).to_expr(1).unwrap();
        assert_eq!(is_curry_y_at(&nested_y.nodes, 0, 1), Some(2));
        let wrap_n = app(lam(Term::Var(0)), lam(lam(y_term.clone()))).to_expr(1).unwrap();
        let (rn, sn) = partial_eval_with_limb(&wrap_n, 1, 64, 512).unwrap();
        assert_eq!((sn.limb_status, rn), (Status::Normal, nested_y.clone()));
        assert!(sn.limb_steps < 20);
        assert_eq!(partial_eval_dag_with_limb(&wrap_n, 1, 512).unwrap().unwrap().0, nested_y);

        // (λf x. f (f x)) (λz. z) (Y step init) with context=1 opaque P0 and giant Nat(10^30).
        let huge = BigUint::from(10u32).pow(30);
        let step = lam(lam(app(app(Term::Var(2), Term::Var(1)), Term::Var(0))));
        let init = app(Term::Var(0), Term::Nat(huge));
        let loop_term = app(app(y_term, step), init);
        let loop_expr = loop_term.to_expr(1).unwrap();
        let wrapped = twice_id(loop_term).to_expr(1).unwrap();

        let (reduced, stats) = partial_eval_with_limb(&wrapped, 1, 1024, 4096).unwrap();
        assert_eq!((stats.limb_status, stats.abstracted_nats), (Status::Normal, 1));
        assert!(stats.limb_steps < 20, "expected < 20 steps, got {}", stats.limb_steps);
        assert_eq!(reduced, loop_expr);

        let (dag_reduced, work, steps) = partial_eval_dag_with_limb(&wrapped, 1, 1024).unwrap().unwrap();
        assert_eq!(dag_reduced, loop_expr);
        assert!(work > 0 && steps < 20);
    }

    #[test]
    fn partial_eval_handles_cycle_without_corrupting_expr() {
        let omega_half = lam(app(Term::Var(0), Term::Var(0)));
        let omega = app(omega_half.clone(), omega_half).to_expr(0).unwrap();
        let (out, stats) = partial_eval_with_limb(&omega, 0, 128, 1024).unwrap();
        assert_eq!((stats.limb_status, &out), (Status::Cycle, &omega));
        assert_eq!(partial_eval_dag_with_limb(&omega, 0, 1024).unwrap(), None);
    }

    #[test]
    fn eval_lid_symbolic_49893849_golden_tower() {
        let res = eval_lid_symbolic(&BigUint::from(49_893_849u64), 8192, 65_536).unwrap();
        assert!(res.is_church && res.work > 0 && !res.size_rank.is_empty());
        assert_eq!(
            (res.label.as_str(), res.value_exact, res.mod_7, res.mod_1000),
            ("N(2^(2^50331648))", None, Some(2), Some(936))
        );
    }

    #[test]
    fn eval_closed_symbolic_balanced_binary_add_10e20() {
        let add = lam(lam(lam(lam(app(
            app(Term::Var(3), Term::Var(1)),
            app(app(Term::Var(2), Term::Var(1)), Term::Var(0)),
        )))));
        let (big, n42) = (BigUint::from(10u32).pow(20), BigUint::from(42u32));
        let expr = app(app(add, Term::Nat(big.clone())), Term::Nat(n42.clone())).to_expr(0).unwrap();
        let expected = &big + &n42;
        let res = eval_closed_symbolic_with_limb(&expr, 8192, 65_536).unwrap().unwrap();
        assert!(res.is_church && !res.size_rank.is_empty() && res.value_exact.as_ref() == Some(&expected));
        assert_eq!((res.mod_7, res.mod_1000), (Some((&expected % 7u32).try_into().unwrap()), Some(42)));
    }

    #[test]
    fn has_beta_redex_and_reusable_engine_variants() {
        let normal = app(app(Term::Var(0), Term::Nat(BigUint::from(7u32))), Term::Nat(BigUint::from(9u32))).to_expr(1).unwrap();
        let redex = app(lam(Term::Var(0)), Term::Var(0)).to_expr(1).unwrap();
        assert!(!has_beta_redex(&normal) && has_beta_redex(&redex));

        let mut engine = Engine::default();
        let (out_n, st_n) = partial_eval_with_engine(&mut engine, &normal, 1, 64, 64).unwrap();
        assert_eq!((out_n, st_n.limb_status, st_n.limb_steps), (normal.clone(), Status::Normal, 0));
        let (out_r, st_r) = partial_eval_with_engine(&mut engine, &redex, 1, 64, 64).unwrap();
        assert_eq!((st_r.limb_status, st_r.limb_steps, out_r), (Status::Normal, 1, Term::Var(0).to_expr(1).unwrap()));
        assert_eq!(partial_eval_dag_with_engine(&mut engine, &normal, 1, 64).unwrap(), Some((normal, 0, 0)));
    }
}
