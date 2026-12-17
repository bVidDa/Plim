//! Pure surface/value/PID helper functions extracted from [`crate::runtime`].
//! Zero floats (`0` floats). `wasm32`-clean.

use crate::ast::SurfaceExpr;
use crate::blind_prog::CompiledBlindProgram;
use crate::compile::CompiledEnv;
use crate::runtime::EvaluatedValue;
use blind_bigint::Nat;
use blind_ir::RegionIr;
use num_bigint::BigUint;
use pimp_codec::{format_bridged_expr, format_expr, BridgedExpr, Expr, Node, NodeKind};
use pimp_eval::{
    bterm_as_nat_with_pool, bterm_to_expr, BTerm, BorrowedBlindRuntime, EvalBudget, EvalSession,
    EvalStatus, FastBlindPlan, StepSpec, SymNat,
};
use std::collections::HashMap;
use std::sync::Arc;

pub(crate) fn unwind_global_call(expr: &SurfaceExpr) -> Option<(String, Vec<SurfaceExpr>)> {
    let (mut chunks, mut cur) = (Vec::new(), expr);
    while let SurfaceExpr::Call { callee, args } = cur {
        chunks.push(args.as_slice());
        cur = callee;
    }
    let SurfaceExpr::Global(name) = cur else { return None };
    let mut flat = Vec::new();
    for chunk in chunks.into_iter().rev() {
        flat.extend(chunk.iter().cloned());
    }
    Some((name.clone(), flat))
}

pub(crate) fn is_blind_free_surface(expr: &SurfaceExpr, env: &CompiledEnv) -> bool {
    match expr {
        SurfaceExpr::Nat(_) | SurfaceExpr::Local(_) => true,
        SurfaceExpr::Global(n) => {
            !env.blind_progs.contains_key(n)
                && env.funcs.get(n).is_none_or(|bf| bf.pids.is_empty())
                && env.globals.get(n).is_none_or(|be| be.pids.is_empty())
        }
        SurfaceExpr::Lam { body, .. } | SurfaceExpr::Project { target: body, .. } => {
            is_blind_free_surface(body, env)
        }
        SurfaceExpr::Call { callee, args } => {
            is_blind_free_surface(callee, env) && args.iter().all(|a| is_blind_free_surface(a, env))
        }
        #[allow(unreachable_patterns)]
        _ => false,
    }
}

pub(crate) fn plan_ir(plan: &FastBlindPlan) -> &Arc<RegionIr> {
    match plan {
        FastBlindPlan::SinglePid { ir, .. } | FastBlindPlan::Fused { ir, .. } => ir,
    }
}

/// Returns `true` when `plan` represents a multi-step or guarded loop (so Tier-0B should
/// evaluate its arguments first even if those arguments contain Blind calls).
pub(crate) fn plan_is_loop(plan: &FastBlindPlan) -> bool {
    match plan {
        FastBlindPlan::SinglePid { steps, stop_var, .. }
        | FastBlindPlan::Fused { steps, stop_var, .. } => {
            stop_var.is_some() || !matches!(steps, StepSpec::One)
        }
    }
}

pub(crate) fn prog_to_fast_plan(prog: &CompiledBlindProgram) -> FastBlindPlan {
    let mut params = vec![None; prog.width];
    for (i, &r) in prog.params.iter().enumerate() {
        params[r] = Some(i);
    }
    let consts = prog.constants.iter().map(|(r, v)| (*r, Nat::from_biguint(v.clone()))).collect();
    FastBlindPlan::SinglePid {
        ir: Arc::clone(&prog.ir),
        params,
        consts,
        steps: StepSpec::One,
        stop_var: None,
        outputs: prog.outputs.clone(),
    }
}

pub(crate) fn sym_nat_to_biguint(sn: &SymNat, max_bits: u64) -> Option<BigUint> {
    match sn {
        SymNat::Small(v) => Some(BigUint::from(*v)),
        SymNat::Big(b) => Some((**b).clone()),
        SymNat::Expr(_) => sn.to_biguint_bounded(max_bits),
    }
}

pub(crate) fn single_val(
    formatted: String, nat_value: Option<BigUint>, steps: usize, status: EvalStatus,
) -> Vec<EvaluatedValue> {
    vec![EvaluatedValue { formatted, nat_value, steps, status }]
}

pub(crate) fn tuple_vals(
    nats: Vec<BigUint>, steps: usize, status: EvalStatus, parens_single: bool,
) -> Vec<EvaluatedValue> {
    let single = parens_single && nats.len() == 1;
    nats.into_iter()
        .map(|n| EvaluatedValue {
            formatted: if single { format!("({n})") } else { n.to_string() },
            nat_value: Some(n),
            steps,
            status,
        })
        .collect()
}

pub(crate) fn extract_expr_church_tuple_nats(
    expr: &Expr, eval: &mut EvalSession, budget: EvalBudget,
) -> Option<Vec<BigUint>> {
    let Node { k: 1, kind: NodeKind::App { right } } = *expr.nodes.first()? else { return None };
    let (mut ranges, mut cur, mut end) = (vec![(right, expr.nodes.len())], 1usize, right);
    loop {
        let node = expr.nodes.get(cur)?;
        match (node.k, &node.kind) {
            (0, NodeKind::App { right: r }) => { ranges.push((*r, end)); cur += 1; end = *r; }
            (0, NodeKind::Var(0)) if cur + 1 == end => break,
            _ => return None,
        }
    }
    ranges
        .into_iter()
        .rev()
        .map(|(start, stop)| {
            let nodes = expr.nodes[start..stop]
                .iter()
                .map(|n| {
                    Some(Node {
                        k: n.k,
                        kind: match &n.kind {
                            NodeKind::Var(0) => return None,
                            NodeKind::Var(v) => NodeKind::Var(*v - 1),
                            NodeKind::Nat(c) => NodeKind::Nat(c.clone()),
                            NodeKind::App { right: r } => NodeKind::App { right: *r - start },
                        },
                    })
                })
                .collect::<Option<Vec<_>>>()?;
            sym_nat_to_biguint(&eval.eval_expr_as_sym_nat(&Expr { nodes }, 0, budget)?, budget.max_pow_bits)
        })
        .collect()
}

fn has_free_var(term: &BTerm, depth: u32) -> bool {
    match term {
        BTerm::Var(i) => *i >= depth,
        BTerm::Lam(b) => has_free_var(b, depth + 1),
        BTerm::App(l, r) => has_free_var(l, depth) || has_free_var(r, depth),
        _ => false,
    }
}

fn extract_church_tuple_nats(
    term: &BTerm, rt: &mut BorrowedBlindRuntime<'_>, budget: EvalBudget,
) -> Option<Vec<BigUint>> {
    let BTerm::Lam(body) = term else { return None };
    let (mut args, mut cur) = (Vec::new(), body.as_ref());
    while let BTerm::App(l, r) = cur {
        args.push(r.as_ref());
        cur = l.as_ref();
    }
    if !matches!(cur, BTerm::Var(0)) || args.is_empty() {
        return None;
    }
    args.reverse();
    args.into_iter()
        .map(|a| (!has_free_var(a, 0)).then(|| bterm_as_nat_with_pool(a, rt, budget)).flatten())
        .collect()
}

pub(crate) fn format_bterm(term: &BTerm, pids: &[BigUint]) -> String {
    if let BTerm::Nat(n) = term {
        return n.to_string();
    }
    if let Some(expr) = bterm_to_expr(term, pids.len()) {
        return if pids.is_empty() {
            format_expr(&expr, 0)
        } else {
            format_bridged_expr(&BridgedExpr { pids: pids.to_vec(), expr })
        };
    }
    format!("{term:?}")
}

pub(crate) fn bterm_to_values(
    term: &BTerm, status: EvalStatus, rt: &mut BorrowedBlindRuntime<'_>, budget: EvalBudget,
    steps: usize,
) -> Vec<EvaluatedValue> {
    if status != EvalStatus::NormalForm {
        return single_val(format_bterm(term, rt.pids()), None, steps, status);
    }
    if let Some(nat) = bterm_as_nat_with_pool(term, rt, budget) {
        return single_val(format_bterm(term, rt.pids()), Some(nat), steps, status);
    }
    if let Some(nats) = extract_church_tuple_nats(term, rt, budget) {
        return tuple_vals(nats, steps, status, true);
    }
    single_val(format_bterm(term, rt.pids()), None, steps, status)
}

pub(crate) fn remap_expr_pids(
    expr: &Expr, old_pids: &[BigUint], pid_map: &HashMap<&BigUint, u64>, shift: u64,
) -> Expr {
    let old_p = old_pids.len() as u64;
    Expr {
        nodes: expr
            .nodes
            .iter()
            .map(|n| Node {
                k: n.k,
                kind: match &n.kind {
                    NodeKind::Var(v) if *v < old_p => NodeKind::Var(pid_map[&old_pids[*v as usize]]),
                    NodeKind::Var(v) => NodeKind::Var(*v + shift),
                    other => other.clone(),
                },
            })
            .collect(),
    }
}

pub(crate) fn remap_bterm_pids(
    term: &BTerm, old_pids: &[BigUint], pid_map: &HashMap<&BigUint, u64>,
) -> BTerm {
    match term {
        BTerm::Pid(i) => BTerm::Pid(pid_map[&old_pids[*i]] as usize),
        BTerm::Lam(b) => BTerm::lam(remap_bterm_pids(b, old_pids, pid_map)),
        BTerm::App(l, r) => BTerm::app(
            remap_bterm_pids(l, old_pids, pid_map),
            remap_bterm_pids(r, old_pids, pid_map),
        ),
        other => other.clone(),
    }
}
