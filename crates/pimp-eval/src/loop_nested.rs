//! Nested `loop` (`for`, `for..while`) and 1-tick `if` (`for (1) while (cond)`) lowering
//! inside fused first-order loop bodies. Zero floats (`0` floats). `wasm32`-clean.

use crate::blind_bridge::BTerm;
use crate::blind_fuse::{extract_proj, extract_stepper, map_nodes, region_to_nodes, uses_var};
use crate::loop_compact::{collect_all_regs, ord_row};
use crate::loop_fuse::{
    compile_body_dag, extract_single_pid_step, peel_step_body, unshift_step, BodyCtx, BodyDag,
    BodyNode, BodyVal, EmitBodyState, OuterResolve, MAX_BODY_SUBST,
};
use blind_codec::{Node as BNode, Row};
use num_bigint::BigUint;
use num_traits::{One, Zero};
use std::collections::{BTreeSet, HashMap, HashSet};

pub(crate) const MAX_NESTING_DEPTH: usize = 4;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum InnerCond {
    StateVar(usize),
    OuterDep(usize),
}

fn push_outer_dep(outer_deps: &mut Vec<usize>, outer_id: usize) -> usize {
    if let Some(pos) = outer_deps.iter().position(|&x| x == outer_id) { return pos; }
    let idx = outer_deps.len();
    outer_deps.push(outer_id);
    idx
}

struct NestedOuter<'a, 'b> {
    parent: &'a mut BodyCtx<'b>,
    outer_deps: &'a mut Vec<usize>,
}

impl OuterResolve for NestedOuter<'_, '_> {
    fn resolve_outer_var(&mut self, odb: usize, child_dag: &mut BodyDag) -> Option<BodyVal> {
        let val = self.parent.value(&BTerm::Var(odb as u32))?;
        let mut map_dep = |oid: usize| -> usize {
            let j = push_outer_dep(self.outer_deps, oid);
            child_dag.intern(BodyNode::OuterParam(j))
        };
        match val {
            BodyVal::Scalar(oid) => Some(BodyVal::Scalar(map_dep(oid))),
            BodyVal::LitTuple(els) => Some(BodyVal::LitTuple(els.into_iter().map(map_dep).collect())),
            BodyVal::Tuple(src, w) => Some(BodyVal::LitTuple(
                (0..w).map(|o| { let oid = self.parent.dag.intern(BodyNode::Proj { src, out: o }); map_dep(oid) }).collect(),
            )),
        }
    }
    fn intern_outer_nat(&mut self, c: BigUint, child_dag: &mut BodyDag) -> usize {
        if c.is_zero() { return child_dag.intern(BodyNode::Nat(c)); }
        let oid = self.parent.intern_nat_id(c);
        let j = push_outer_dep(self.outer_deps, oid);
        child_dag.intern(BodyNode::OuterParam(j))
    }
}

enum ParsedInnerStep { SinglePid(usize), General(BTerm) }

fn parse_inner_cond(
    cond_s: &BTerm, m: usize, tup: bool, parent: &mut BodyCtx<'_>, outer_deps: &mut Vec<usize>,
) -> Option<InnerCond> {
    if tup {
        if let BTerm::App(sv, pi) = cond_s {
            if matches!(sv.as_ref(), BTerm::Var(0)) {
                if let Some((pw, g)) = extract_proj(pi) { if pw == m { return Some(InnerCond::StateVar(g)); } }
            }
        }
    } else if matches!(cond_s, BTerm::Var(0)) {
        return Some(InnerCond::StateVar(0));
    }
    if !uses_var(cond_s, 0) {
        let outer_id = parent.scalar(&cond_s.shift(-1, 0))?;
        return Some(InnerCond::OuterDep(push_outer_dep(outer_deps, outer_id)));
    }
    None
}

fn parse_inner_guarded(
    body: &BTerm, m: usize, tup: bool, parent: &mut BodyCtx<'_>, outer_deps: &mut Vec<usize>,
) -> Option<(InnerCond, ParsedInnerStep)> {
    let BTerm::App(ct, els) = body else { return None };
    let BTerm::App(cond_s, then_lam) = ct.as_ref() else { return None };
    let BTerm::Lam(then_b) = then_lam.as_ref() else { return None };
    if !matches!(els.as_ref(), BTerm::Var(0)) { return None; }
    let cond = parse_inner_cond(cond_s, m, tup, parent, outer_deps)?;
    if tup {
        if let Some(pid) = extract_single_pid_step(then_b) {
            if parent.irs.get(pid).is_some_and(|ir| ir.width == m) {
                return Some((cond, ParsedInnerStep::SinglePid(pid)));
            }
        }
    }
    let step_body = peel_step_body(&unshift_step(then_b, 2, tup)?, m, tup)?;
    Some((cond, ParsedInnerStep::General(step_body)))
}

/// Lower a nested bounded `for`, `for..while`, or 1-tick `if` (`for (1) while (cond)`).
pub(crate) fn try_lower_nested_loop(parent: &mut BodyCtx<'_>, f: &BTerm, s0: &BTerm) -> Option<BodyVal> {
    if parent.depth >= MAX_NESTING_DEPTH { return None; }
    let (mult, count_t, stepper_t) = match f {
        BTerm::App(c, s) => match (c.as_ref(), s.as_ref()) {
            (BTerm::Nat(k), BTerm::App(c2, s2)) => (k.clone(), c2.as_ref(), s2.as_ref()),
            _ => (BigUint::one(), c.as_ref(), s.as_ref()),
        },
        _ => return None,
    };
    if !matches!(stepper_t, BTerm::Lam(_)) || extract_stepper(stepper_t).is_some() { return None; }
    let (init, inner_tup) = if let Some(els) = parent.try_lit_tuple(s0) {
        (els, true)
    } else {
        match parent.value(s0)? {
            BodyVal::LitTuple(els) => (els, true),
            BodyVal::Tuple(src, w) => ((0..w).map(|out| parent.dag.intern(BodyNode::Proj { src, out })).collect(), true),
            BodyVal::Scalar(id) => (vec![id], false),
        }
    };
    let m = init.len();
    if m == 0 { return None; }
    let timer = parent.scalar(count_t)?;
    let mult_id = (!mult.is_one()).then(|| parent.intern_nat_id(mult));
    let mut outer_deps: Vec<usize> = Vec::new();
    let BTerm::Lam(gb) = stepper_t else { return None };
    let (inner_cond, parsed_step) = if let Some((c, st)) = parse_inner_guarded(gb, m, inner_tup, parent, &mut outer_deps) {
        (Some(c), st)
    } else {
        (None, ParsedInnerStep::General(peel_step_body(stepper_t, m, inner_tup)?))
    };

    let (inner_body, inner_width) = match parsed_step {
        ParsedInnerStep::SinglePid(pid) => {
            let ir = parent.irs.get(pid)?;
            if ir.width != m { return None; }
            (region_to_nodes(ir, &|lv| lv), m + outer_deps.len())
        }
        ParsedInnerStep::General(step_body) => {
            let mut inner_dag = BodyDag::default();
            let irs = parent.irs;
            let next_depth = parent.depth + 1;
            let next_ids = {
                let mut nested_outer = NestedOuter { parent, outer_deps: &mut outer_deps };
                let mut child = BodyCtx {
                    dag: &mut inner_dag, irs, env: Vec::new(), m, tup: inner_tup,
                    outer: &mut nested_outer, fuel: MAX_BODY_SUBST, depth: next_depth,
                };
                match child.value(&step_body)? {
                    BodyVal::Scalar(id) if !inner_tup => vec![id],
                    BodyVal::LitTuple(els) if inner_tup && els.len() == m => els,
                    BodyVal::Tuple(src, w) if inner_tup && w == m => (0..m).map(|out| child.dag.intern(BodyNode::Proj { src, out })).collect(),
                    _ => return None,
                }
            };
            let k = outer_deps.len();
            let compiled = compile_body_dag(&inner_dag, &next_ids, m, Some(k), None, irs)?;
            let fixed = (m + k) as u32;
            let mut all = BTreeSet::new();
            collect_all_regs(&compiled.nodes, &mut all);
            let (mut smap, mut next_s) = (HashMap::new(), fixed);
            for r in all {
                if r >= fixed { smap.entry(r).or_insert_with(|| { let id = next_s; next_s += 1; id }); }
            }
            (map_nodes(&compiled.nodes, &|v| if v < fixed { v } else { smap[&v] }), next_s as usize)
        }
    };

    let loop_id = parent.dag.intern(BodyNode::NestedLoop {
        timer, mult_id, init, outer_deps, inner_cond, inner_body, inner_width,
    });
    if inner_tup { Some(BodyVal::Tuple(loop_id, m)) }
    else { Some(BodyVal::Scalar(parent.dag.intern(BodyNode::Proj { src: loop_id, out: 0 }))) }
}

/// Emit a [`BodyNode::NestedLoop`] with strict per-operand `take(...)` aliasing isolation.
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_nested_loop(
    timer: usize, mult_id: Option<usize>, init: &[usize], outer_deps: &[usize],
    inner_cond: Option<&InnerCond>, inner_body: &[BNode], inner_width: usize,
    st: &mut EmitBodyState<'_>,
) -> Vec<u32> {
    let t = st.take(timer);
    let mv_opt = mult_id.map(|mid| st.take(mid));
    let state_regs: Vec<u32> = init.iter().map(|&a| st.take(a)).collect();
    let mut used_direct: HashSet<u32> = HashSet::new();
    let dep_regs: Vec<u32> = outer_deps.iter().map(|&a| {
        if let Some(inv_r) = st.is_inv_reg[a] {
            if !used_direct.contains(&inv_r) {
                st.uses[a] -= 1;
                used_direct.insert(inv_r);
                return inv_r;
            }
        }
        st.take(a)
    }).collect();
    if inner_body.is_empty() { return state_regs; }
    let mut reg_map = Vec::with_capacity(inner_width.max(state_regs.len() + dep_regs.len()));
    reg_map.extend_from_slice(&state_regs);
    reg_map.extend_from_slice(&dep_regs);
    while reg_map.len() < inner_width { reg_map.push(st.nr); st.nr += 1; }
    let mapped_body = map_nodes(inner_body, &|lv| reg_map[lv as usize]);
    let guard: Vec<u32> = match inner_cond {
        None => vec![],
        Some(InnerCond::StateVar(g)) => vec![state_regs[*g]],
        Some(InnerCond::OuterDep(j)) => vec![dep_regs[*j]],
    };
    let node = match mv_opt {
        None => BNode::Call { header: Row::new(vec![t], guard, vec![]), body: mapped_body },
        Some(mv) => {
            let (mr, mb) = (st.nr, st.nr + 1); st.nr += 2;
            BNode::Call {
                header: Row::new(vec![t], guard.clone(), vec![]),
                body: vec![
                    ord_row(vec![mv], vec![mr, mb]),
                    ord_row(vec![mb], vec![mv]),
                    BNode::Call { header: Row::new(vec![mr], guard, vec![]), body: mapped_body },
                ],
            }
        }
    };
    st.em.push(node);
    state_regs
}
