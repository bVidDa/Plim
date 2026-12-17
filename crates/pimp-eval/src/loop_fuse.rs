//! First-order loop fusion (`for`, `for..while`, `while`, nested `for`/`if`) into
//! width-compacted zero-closure [`FastBlindPlan`]s. Zero floats (`0`). `wasm32`-clean.

use crate::blind_bridge::BTerm;
use crate::blind_fuse::{
    beta_reduce_mode, canonicalize_nodes, collect_spine, extract_proj, extract_stepper, is_y,
    live_rows, map_nodes, region_to_nodes, uses_var, FastBlindPlan, StepSpec,
};
use crate::loop_compact::{
    compact_loop_nodes, emit_epilogue_commit, is_conserved_var, ord_row, pin_unmentioned_regs,
    post_compact_blind_v3,
};
use crate::loop_nested::{emit_nested_loop, try_lower_nested_loop, InnerCond};
use blind_bigint::Nat;
use blind_codec::{Node as BNode, Row};
use blind_ir::{lower_tree, RegionIr};
use num_bigint::BigUint;
use num_traits::{One, Zero};
use pimp_codec::Func;
use std::{collections::{HashMap, HashSet}, sync::Arc};

pub(crate) const MAX_BODY_SUBST: usize = 64;

#[derive(Clone)]
enum InitVal { Param(usize), Nat(BigUint) }
#[derive(Clone)]
pub(crate) enum CondSpec { StateVar(usize), OuterParam(usize), Nat(BigUint) }
enum LoopKind {
    SinglePid { pid: usize, inits: Vec<InitVal>, steps: StepSpec, stop_var: Option<usize> },
    General { inits: Vec<InitVal>, steps: StepSpec, cond: Option<CondSpec>, step_body: BTerm, tuple_state: bool, ctx: usize },
}
impl LoopKind {
    fn width(&self) -> usize { match self { Self::SinglePid { inits, .. } | Self::General { inits, .. } => inits.len() } }
}
enum FuncSlot { Term(BTerm, usize), LoopTuple(usize), LoopOut(usize) }

fn inline_func_terms(t: &BTerm, lam_d: u32, ctx: usize, arity: usize, env: &[FuncSlot]) -> BTerm {
    match t {
        BTerm::Var(db) if *db >= lam_d && ((*db - lam_d) as usize) < ctx => {
            let slot = ctx - 1 - (*db - lam_d) as usize;
            if slot >= arity { if let Some(FuncSlot::Term(lt, lc)) = env.get(slot - arity) { return lt.shift((lam_d as usize + ctx - *lc) as i32, 0); } }
            t.clone()
        }
        BTerm::Lam(b) => BTerm::lam(inline_func_terms(b, lam_d + 1, ctx, arity, env)),
        BTerm::App(l, r) => BTerm::app(inline_func_terms(l, lam_d, ctx, arity, env), inline_func_terms(r, lam_d, ctx, arity, env)),
        _ => t.clone(),
    }
}
fn parse_init_val(t: &BTerm, ctx: usize, arity: usize) -> Option<InitVal> {
    match beta_reduce_mode(t.clone(), false) {
        BTerm::Nat(c) => Some(InitVal::Nat(c)),
        BTerm::Var(db) if (db as usize) < ctx => (ctx - 1 - db as usize).checked_sub(0).filter(|&s| s < arity).map(InitVal::Param),
        _ => None,
    }
}
fn parse_step_spec(t: &BTerm, mult: BigUint, ctx: usize, arity: usize) -> Option<StepSpec> {
    match parse_init_val(t, ctx, arity)? {
        InitVal::Nat(n) => { let tot = n * mult; Some(if tot.is_one() { StepSpec::One } else { StepSpec::Literal(tot) }) }
        InitVal::Param(p) => Some(if mult.is_one() { StepSpec::Param(p) } else { StepSpec::MultParam { param: p, mult } }),
    }
}
fn parse_s0(s0: &BTerm, ctx: usize, arity: usize) -> Option<(Vec<InitVal>, bool)> {
    if let BTerm::Lam(b) = s0 {
        let (head, args) = collect_spine(b);
        if matches!(head, BTerm::Var(0)) && !args.is_empty() && !args.iter().any(|a| uses_var(a, 0)) {
            return Some((args.into_iter().map(|a| parse_init_val(&a.shift(-1, 0), ctx, arity)).collect::<Option<Vec<_>>>()?, true));
        }
    }
    Some((vec![parse_init_val(s0, ctx, arity)?], false))
}
fn parse_cond(cond_s: &BTerm, m: usize, tup: bool, extra: usize, ctx: usize, arity: usize) -> Option<CondSpec> {
    if tup {
        if let BTerm::App(sv, pi) = cond_s {
            if matches!(sv.as_ref(), BTerm::Var(0)) { if let Some((pw, g)) = extract_proj(pi) { if pw == m { return Some(CondSpec::StateVar(g)); } } }
        }
    } else if matches!(cond_s, BTerm::Var(0)) { return Some(CondSpec::StateVar(0)); }
    match beta_reduce_mode(cond_s.clone(), false) {
        BTerm::Nat(c) => Some(CondSpec::Nat(c)),
        BTerm::Var(db) if (db as usize) >= extra && (db as usize) < ctx + extra => Some(ctx + extra - 1 - db as usize).filter(|&s| s < arity).map(CondSpec::OuterParam),
        _ => None,
    }
}
fn peel_lams(mut t: &BTerm, count: usize) -> Option<&BTerm> { for _ in 0..count { let BTerm::Lam(b) = t else { return None }; t = b; } Some(t) }
pub(crate) fn peel_step_body(step: &BTerm, m: usize, tup: bool) -> Option<BTerm> {
    let BTerm::Lam(sb) = step else { return None };
    if !tup { return Some((**sb).clone()); }
    match sb.as_ref() { BTerm::App(sv, cont) if matches!(sv.as_ref(), BTerm::Var(0)) => peel_lams(cont, m).cloned(), _ => None }
}
pub(crate) fn extract_single_pid_step(step_t: &BTerm) -> Option<usize> {
    let BTerm::App(l, r) = step_t else { return None };
    match (l.as_ref(), r.as_ref()) {
        (BTerm::Var(1), BTerm::Pid(p)) => Some(*p),
        (BTerm::Lam(b), BTerm::Var(1)) => match b.as_ref() { BTerm::App(x, y) if matches!(x.as_ref(), BTerm::Var(0)) => if let BTerm::Pid(p) = y.as_ref() { Some(*p) } else { None }, _ => None },
        _ => None,
    }
}
pub(crate) fn unshift_step(step_app: &BTerm, d: u32, tup: bool) -> Option<BTerm> {
    let BTerm::App(l, r) = step_app else { return None };
    if matches!(r.as_ref(), BTerm::Var(1)) && (0..d).all(|v| !uses_var(l, v)) { return Some(l.shift(-(d as i32), 0)); }
    if tup && matches!(l.as_ref(), BTerm::Var(1)) && (0..d).all(|v| !uses_var(r, v)) { return Some(BTerm::lam(BTerm::app(BTerm::Var(0), r.shift(-((d - 1) as i32), 0)))); }
    None
}
#[allow(clippy::too_many_arguments)]
fn parse_guarded(body: &BTerm, rec: bool, inits: Vec<InitVal>, tup: bool, steps: StepSpec, ctx: usize, arity: usize, irs: &[Arc<RegionIr>]) -> Option<(LoopKind, bool)> {
    let (m, extra, depth) = (inits.len(), if rec { 2 } else { 1 }, if rec { 3 } else { 2 });
    let BTerm::App(ct, els) = body else { return None };
    let BTerm::App(cond_s, then_lam) = ct.as_ref() else { return None };
    let BTerm::Lam(then_b) = then_lam.as_ref() else { return None };
    if !matches!(els.as_ref(), BTerm::Var(0)) { return None; }
    let step_app = if rec { let BTerm::App(rv, sa) = then_b.as_ref() else { return None }; if !matches!(rv.as_ref(), BTerm::Var(2)) { return None; } sa } else { then_b };
    if tup {
        if let (Some(pid), Some(CondSpec::StateVar(g))) = (extract_single_pid_step(step_app), parse_cond(cond_s, m, true, extra, ctx, arity)) {
            if irs.get(pid).is_some_and(|ir| ir.width == m) { return Some((LoopKind::SinglePid { pid, inits, steps, stop_var: Some(g) }, true)); }
        }
    }
    let (cond, step_body) = (parse_cond(cond_s, m, tup, extra, ctx, arity)?, peel_step_body(&unshift_step(step_app, depth, tup)?, m, tup)?);
    Some((LoopKind::General { inits, steps, cond: Some(cond), step_body, tuple_state: tup, ctx }, tup))
}
fn parse_loop_term(term: &BTerm, ctx: usize, arity: usize, irs: &[Arc<RegionIr>]) -> Option<(LoopKind, bool)> {
    let BTerm::App(f, s0) = term else { return None };
    let (inits, tup) = parse_s0(s0, ctx, arity)?;
    let m = inits.len();
    if let BTerm::App(y, rec_body) = f.as_ref() {
        if is_y(y) { return parse_guarded(peel_lams(rec_body, 2)?, true, inits, tup, StepSpec::Unbounded, ctx, arity, irs); }
    }
    let (mult, count_t, stepper_t) = match f.as_ref() {
        BTerm::App(c, s) => match (c.as_ref(), s.as_ref()) { (BTerm::Nat(k), BTerm::App(c2, s2)) => (k.clone(), c2.as_ref(), s2.as_ref()), _ => (BigUint::one(), c.as_ref(), s.as_ref()) },
        _ => return None,
    };
    if tup {
        if let Some((pid, sm)) = extract_stepper(stepper_t) {
            if irs.get(pid)?.width == m { return Some((LoopKind::SinglePid { pid, inits, steps: parse_step_spec(count_t, mult * sm, ctx, arity)?, stop_var: None }, true)); }
        }
    }
    let steps = parse_step_spec(count_t, mult, ctx, arity)?;
    if let BTerm::Lam(gb) = stepper_t { if let Some(res) = parse_guarded(gb, false, inits.clone(), tup, steps.clone(), ctx, arity, irs) { return Some(res); } }
    Some((LoopKind::General { inits, steps, cond: None, step_body: peel_step_body(stepper_t, m, tup)?, tuple_state: tup, ctx }, tup))
}

// --- Loop Step Body DAG Lowering (let, CPS destructuring, StepLoop, NestedLoop, Proj) ---
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum BodyNode {
    StateVar(usize), OuterParam(usize), Nat(BigUint),
    PidCall { pid: usize, args: Vec<usize> },
    StepLoop { pid: usize, timer: usize, mult_id: Option<usize>, init: Vec<usize> },
    NestedLoop { timer: usize, mult_id: Option<usize>, init: Vec<usize>, outer_deps: Vec<usize>, inner_cond: Option<InnerCond>, inner_body: Vec<BNode>, inner_width: usize },
    Proj { src: usize, out: usize },
}
#[derive(Default)]
pub(crate) struct BodyDag { pub(crate) nodes: Vec<BodyNode>, intern: HashMap<BodyNode, usize> }
impl BodyDag {
    pub(crate) fn intern(&mut self, n: BodyNode) -> usize {
        if let Some(&id) = self.intern.get(&n) { return id; }
        let id = self.nodes.len(); self.nodes.push(n.clone()); self.intern.insert(n, id); id
    }
}
#[derive(Clone)]
pub(crate) enum BodyVal { Scalar(usize), Tuple(usize, usize), LitTuple(Vec<usize>) }
pub(crate) trait OuterResolve {
    fn resolve_outer_var(&mut self, odb: usize, child_dag: &mut BodyDag) -> Option<BodyVal>;
    fn intern_outer_nat(&mut self, c: BigUint, child_dag: &mut BodyDag) -> usize;
}
struct TopOuter { ctx: usize, arity: usize }
impl OuterResolve for TopOuter {
    fn resolve_outer_var(&mut self, odb: usize, child_dag: &mut BodyDag) -> Option<BodyVal> {
        (odb < self.ctx).then(|| self.ctx - 1 - odb).filter(|&s| s < self.arity).map(|s| BodyVal::Scalar(child_dag.intern(BodyNode::OuterParam(s))))
    }
    fn intern_outer_nat(&mut self, c: BigUint, child_dag: &mut BodyDag) -> usize { child_dag.intern(BodyNode::Nat(c)) }
}
pub(crate) struct BodyCtx<'a> {
    pub(crate) dag: &'a mut BodyDag, pub(crate) irs: &'a [Arc<RegionIr>], pub(crate) env: Vec<BodyVal>,
    pub(crate) m: usize, pub(crate) tup: bool, pub(crate) outer: &'a mut dyn OuterResolve,
    pub(crate) fuel: usize, pub(crate) depth: usize,
}
impl BodyCtx<'_> {
    pub(crate) fn scalar(&mut self, t: &BTerm) -> Option<usize> { match self.value(t)? { BodyVal::Scalar(id) => Some(id), _ => None } }
    fn with_env(&mut self, vals: Vec<BodyVal>, body: &BTerm) -> Option<BodyVal> { let n = vals.len(); self.env.extend(vals); let r = self.value(body); self.env.truncate(self.env.len() - n); r }
    pub(crate) fn intern_nat_id(&mut self, c: BigUint) -> usize { self.outer.intern_outer_nat(c, self.dag) }
    fn resolve_outer(&mut self, odb: usize) -> Option<BodyVal> { self.outer.resolve_outer_var(odb, self.dag) }
    pub(crate) fn try_lit_tuple(&mut self, t: &BTerm) -> Option<Vec<usize>> {
        let BTerm::Lam(b) = t else { return None };
        let (head, args) = collect_spine(b);
        if !matches!(head, BTerm::Var(0)) || args.is_empty() || args.iter().any(|a| uses_var(a, 0)) { return None; }
        args.into_iter().map(|a| self.scalar(&a.shift(-1, 0))).collect()
    }
    fn step(&mut self, f: &BTerm, state: &BTerm) -> Option<BodyVal> {
        let (pid, timer, mult) = match f {
            BTerm::App(c, s) => if let Some((p, m)) = extract_stepper(s) { (p, self.scalar(c)?, m) }
                else if let (BTerm::Nat(n), BTerm::App(c2, s2)) = (c.as_ref(), s.as_ref()) { let (p, m) = extract_stepper(s2)?; (p, self.scalar(c2)?, n * m) } else { return None },
            BTerm::Lam(_) => { let (p, m) = extract_stepper(f)?; (p, self.intern_nat_id(m), BigUint::one()) }
            _ => return None,
        };
        let w = self.irs.get(pid)?.width;
        let init = match self.value(state)? { BodyVal::LitTuple(e) if e.len() == w => e, BodyVal::Tuple(s, tw) if tw == w => (0..w).map(|o| self.dag.intern(BodyNode::Proj { src: s, out: o })).collect(), _ => return None };
        let mult_id = (!mult.is_one()).then(|| self.intern_nat_id(mult));
        Some(BodyVal::Tuple(self.dag.intern(BodyNode::StepLoop { pid, timer, mult_id, init }), w))
    }
    pub(crate) fn value(&mut self, term: &BTerm) -> Option<BodyVal> {
        match term {
            BTerm::Var(db) => {
                let (d, llen) = (*db as usize, self.env.len());
                if d < llen { return Some(self.env[llen - 1 - d].clone()); }
                let rem = d - llen;
                if !self.tup {
                    if rem == 0 { Some(BodyVal::Scalar(self.dag.intern(BodyNode::StateVar(0)))) } else { self.resolve_outer(rem - 1) }
                } else if rem < self.m { Some(BodyVal::Scalar(self.dag.intern(BodyNode::StateVar(self.m - 1 - rem)))) }
                else if rem == self.m { Some(BodyVal::LitTuple((0..self.m).map(|i| self.dag.intern(BodyNode::StateVar(i))).collect())) }
                else { self.resolve_outer(rem - (self.m + 1)) }
            }
            BTerm::Nat(c) => Some(BodyVal::Scalar(self.intern_nat_id(c.clone()))),
            BTerm::Lam(_) => self.try_lit_tuple(term).map(BodyVal::LitTuple),
            BTerm::App(f, x) => {
                if let Some((pw, out)) = extract_proj(x) {
                    return match self.value(f)? { BodyVal::Tuple(src, w) if w == pw => Some(BodyVal::Scalar(self.dag.intern(BodyNode::Proj { src, out }))), BodyVal::LitTuple(e) if e.len() == pw => Some(BodyVal::Scalar(e[out])), _ => None };
                }
                if matches!(x.as_ref(), BTerm::Lam(_)) {
                    if let Some(els) = self.try_lit_tuple(f) { if let Some(inner) = peel_lams(x, els.len()) { return self.with_env(els.into_iter().map(BodyVal::Scalar).collect(), inner); } }
                }
                let (head, args) = collect_spine(term);
                if matches!(head, BTerm::Lam(_)) && !args.is_empty() {
                    let (mut k, mut cur) = (0usize, head); while let BTerm::Lam(b) = cur { k += 1; cur = b; }
                    if args.len() <= k { if let Some(vals) = args.iter().map(|a| self.value(a)).collect::<Option<Vec<_>>>() { return self.with_env(vals, peel_lams(head, args.len())?); } }
                    if self.fuel == 0 { return None; }
                    self.fuel -= 1;
                    let take = k.min(args.len());
                    let mut red = head.clone();
                    for a in &args[..take] { let BTerm::Lam(b) = red else { unreachable!() }; red = b.subst(0, a); }
                    for a in &args[take..] { red = BTerm::app(red, (*a).clone()); }
                    return self.value(&red);
                }
                if let BTerm::Pid(pid) = *head {
                    let w = self.irs.get(pid)?.width;
                    if args.len() == w { let a = args.into_iter().map(|a| self.scalar(a)).collect::<Option<Vec<_>>>()?; return Some(BodyVal::Tuple(self.dag.intern(BodyNode::PidCall { pid, args: a }), w)); }
                }
                if matches!(x.as_ref(), BTerm::Lam(_)) {
                    if let Some(val) = self.value(f) {
                        let sc: Vec<usize> = match val { BodyVal::Tuple(s, w) => (0..w).map(|o| self.dag.intern(BodyNode::Proj { src: s, out: o })).collect(), BodyVal::LitTuple(e) => e, BodyVal::Scalar(_) => return None };
                        if let Some(inner) = peel_lams(x, sc.len()) { return self.with_env(sc.into_iter().map(BodyVal::Scalar).collect(), inner); }
                    }
                }
                self.step(f, x).or_else(|| try_lower_nested_loop(self, f, x))
            }
            _ => None,
        }
    }
}

// --- Pass 1-5 Compacted TIPL Lowering (shared by outer & nested loop bodies) ---
pub(crate) struct EmitBodyState<'a> {
    pub(crate) dag: &'a BodyDag, pub(crate) uses: Vec<usize>, pub(crate) cur: Vec<Option<u32>>,
    pub(crate) is_inv_reg: Vec<Option<u32>>, pub(crate) nr: u32, pub(crate) em: Vec<BNode>,
}
impl EmitBodyState<'_> {
    pub(crate) fn take(&mut self, id: usize) -> u32 {
        self.uses[id] -= 1;
        if let Some(inv_r) = self.is_inv_reg[id] {
            let (cp, bak) = (self.nr, self.nr + 1); self.nr += 2;
            self.em.push(ord_row(vec![inv_r], vec![cp, bak]));
            self.em.push(ord_row(vec![bak], vec![inv_r]));
            return cp;
        }
        if matches!(&self.dag.nodes[id], BodyNode::Nat(c) if c.is_zero()) { let r = self.nr; self.nr += 1; return r; }
        let v = self.cur[id].expect("body scalar reg assigned");
        if self.uses[id] == 0 { v } else {
            let (cp, kp) = (self.nr, self.nr + 1); self.nr += 2;
            self.em.push(ord_row(vec![v], vec![cp, kp])); self.cur[id] = Some(kp); cp
        }
    }
    fn take_call_args(&mut self, pid_nodes: &[BNode], args: &[usize]) -> (Vec<u32>, Vec<Option<u32>>) {
        let zero_args: HashSet<u32> = args.iter().enumerate().filter_map(|(i, &a)| matches!(&self.dag.nodes[a], BodyNode::Nat(c) if c.is_zero()).then_some(i as u32)).collect();
        let (mut used_direct, mut regs, mut inv_out) = (HashSet::new(), Vec::with_capacity(args.len()), Vec::with_capacity(args.len()));
        for (lv, &a) in args.iter().enumerate() {
            if let Some(inv_r) = self.is_inv_reg[a] {
                if !used_direct.contains(&inv_r) && is_conserved_var(pid_nodes, lv as u32, &zero_args) {
                    self.uses[a] -= 1; used_direct.insert(inv_r); regs.push(inv_r); inv_out.push(Some(inv_r)); continue;
                }
            }
            regs.push(self.take(a)); inv_out.push(None);
        }
        (regs, inv_out)
    }
}
pub(crate) struct CompiledBody {
    pub(crate) nodes: Vec<BNode>, pub(crate) state_regs: Vec<u32>, pub(crate) inv_params: Vec<(u32, usize)>,
    pub(crate) inv_consts: Vec<(u32, BigUint)>, pub(crate) stop_raw: Option<u32>, pub(crate) nr: u32,
}
pub(crate) fn compile_body_dag(
    dag: &BodyDag, next_ids: &[usize], m: usize, fixed_outer_deps: Option<usize>,
    cond: Option<CondSpec>, irs: &[Arc<RegionIr>],
) -> Option<CompiledBody> {
    let (n, mut reach, mut stack, mut uses) = (dag.nodes.len(), vec![false; dag.nodes.len()], next_ids.to_vec(), vec![0usize; dag.nodes.len()]);
    while let Some(id) = stack.pop() {
        if reach[id] { continue; }
        reach[id] = true;
        match &dag.nodes[id] {
            BodyNode::PidCall { args, .. } => for &a in args { uses[a] += 1; stack.push(a); },
            BodyNode::StepLoop { timer, mult_id, init, .. } => { uses[*timer] += 1; stack.push(*timer); if let Some(mid) = *mult_id { uses[mid] += 1; stack.push(mid); } for &a in init { uses[a] += 1; stack.push(a); } }
            BodyNode::NestedLoop { timer, mult_id, init, outer_deps, .. } => { uses[*timer] += 1; stack.push(*timer); if let Some(mid) = *mult_id { uses[mid] += 1; stack.push(mid); } for &a in init.iter().chain(outer_deps) { uses[a] += 1; stack.push(a); } }
            BodyNode::Proj { src, .. } => stack.push(*src),
            _ => {}
        }
    }
    for &id in next_ids { uses[id] += 1; }
    let state_regs: Vec<u32> = (0..m as u32).collect();
    let mut nr = (m + fixed_outer_deps.unwrap_or(0)) as u32;
    let (mut inv_params, mut inv_consts, mut p_inv, mut c_inv) = (Vec::new(), Vec::new(), HashMap::new(), HashMap::new());
    let (mut cur, mut is_inv_reg) = (vec![None; n], vec![None; n]);
    for id in 0..n {
        if !reach[id] { continue; }
        match &dag.nodes[id] {
            BodyNode::StateVar(i) => cur[id] = Some(state_regs[*i]),
            BodyNode::OuterParam(p) => {
                let r = if fixed_outer_deps.is_some() { (m + *p) as u32 } else { *p_inv.entry(*p).or_insert_with(|| { let r = nr; nr += 1; inv_params.push((r, *p)); r }) };
                is_inv_reg[id] = Some(r);
            }
            BodyNode::Nat(c) if !c.is_zero() => {
                let r = *c_inv.entry(c.clone()).or_insert_with(|| { let r = nr; nr += 1; inv_consts.push((r, c.clone())); r });
                is_inv_reg[id] = Some(r);
            }
            _ => {}
        }
    }
    let stop_raw: Option<u32> = match cond {
        None => None,
        Some(CondSpec::StateVar(g)) => Some(state_regs[g]),
        Some(CondSpec::OuterParam(p)) => Some(*p_inv.entry(p).or_insert_with(|| { let r = nr; nr += 1; inv_params.push((r, p)); r })),
        Some(CondSpec::Nat(c)) if c.is_zero() => { let r = nr; nr += 1; Some(r) }
        Some(CondSpec::Nat(c)) => Some(*c_inv.entry(c.clone()).or_insert_with(|| { let r = nr; nr += 1; inv_consts.push((r, c)); r })),
    };
    let mut st = EmitBodyState { dag, uses, cur, is_inv_reg, nr, em: Vec::new() };
    let (mut tuple_regs, mut tuple_inv) = (vec![Vec::new(); n], vec![Vec::new(); n]);
    for id in 0..n {
        if !reach[id] { continue; }
        match &dag.nodes[id] {
            BodyNode::PidCall { pid, args } => {
                let pnodes = region_to_nodes(&irs[*pid], &|v| v);
                let (regs, inv_out) = st.take_call_args(&pnodes, args);
                st.em.extend(map_nodes(&pnodes, &|lv| regs[lv as usize]));
                tuple_regs[id] = regs; tuple_inv[id] = inv_out;
            }
            BodyNode::StepLoop { pid, timer, mult_id, init } => {
                let (t, mv_opt, pnodes) = (st.take(*timer), mult_id.map(|mid| st.take(mid)), region_to_nodes(&irs[*pid], &|v| v));
                let (regs, inv_out) = st.take_call_args(&pnodes, init);
                let body = map_nodes(&pnodes, &|lv| regs[lv as usize]);
                st.em.push(match mv_opt {
                    None => BNode::Call { header: Row::new(vec![t], vec![], vec![]), body },
                    Some(mv) => { let (mr, mb) = (st.nr, st.nr + 1); st.nr += 2; BNode::Call { header: Row::new(vec![t], vec![], vec![]), body: vec![ord_row(vec![mv], vec![mr, mb]), ord_row(vec![mb], vec![mv]), BNode::Call { header: Row::new(vec![mr], vec![], vec![]), body }] } }
                });
                tuple_regs[id] = regs; tuple_inv[id] = inv_out;
            }
            BodyNode::NestedLoop { timer, mult_id, init, outer_deps, inner_cond, inner_body, inner_width } => {
                let regs = emit_nested_loop(*timer, *mult_id, init, outer_deps, inner_cond.as_ref(), inner_body, *inner_width, &mut st);
                tuple_inv[id] = vec![None; regs.len()]; tuple_regs[id] = regs;
            }
            BodyNode::Proj { src, out } => if let Some(inv_r) = tuple_inv[*src][*out] { st.is_inv_reg[id] = Some(inv_r); } else { st.cur[id] = Some(tuple_regs[*src][*out]); },
            _ => {}
        }
    }
    let next_regs: Vec<u32> = next_ids.iter().map(|&id| st.take(id)).collect();
    let mut inv_regs: HashSet<u32> = inv_params.iter().map(|&(r, _)| r).chain(inv_consts.iter().map(|&(r, _)| r)).collect();
    if let Some(k) = fixed_outer_deps { inv_regs.extend((m as u32)..((m + k) as u32)); }
    st.em = live_rows(&st.em, &next_regs.iter().copied().chain(inv_regs.iter().copied()).collect()).0;
    emit_epilogue_commit(&mut st.em, &state_regs, &next_regs, &inv_regs, stop_raw, &mut st.nr);
    let boundary_live: HashSet<u32> = state_regs.iter().copied().chain(inv_regs).chain(stop_raw).collect();
    compact_loop_nodes(&mut st.em, &boundary_live);
    Some(CompiledBody { nodes: st.em, state_regs, inv_params, inv_consts, stop_raw, nr: st.nr })
}

fn compile_single_pid(pid: usize, inits: &[InitVal], steps: StepSpec, stop_var: Option<usize>, outputs: Vec<usize>, irs: &[Arc<RegionIr>]) -> Option<FastBlindPlan> {
    let ir = Arc::clone(irs.get(pid)?);
    if inits.len() != ir.width { return None; }
    let (mut params, mut consts) = (vec![None; ir.width], Vec::new());
    for (r, iv) in inits.iter().enumerate() {
        match iv { InitVal::Param(p) => params[r] = Some(*p), InitVal::Nat(c) if !c.is_zero() => consts.push((r, Nat::from_biguint(c.clone()))), _ => {} }
    }
    Some(FastBlindPlan::SinglePid { ir, params, consts, steps, stop_var, outputs })
}
#[allow(clippy::too_many_arguments)]
fn compile_general_loop(inits: &[InitVal], steps: StepSpec, cond: Option<CondSpec>, step_body: &BTerm, tup: bool, ctx: usize, arity: usize, outputs: &[usize], irs: &[Arc<RegionIr>]) -> Option<FastBlindPlan> {
    let (m, mut dag) = (inits.len(), BodyDag::default());
    let next_ids = {
        let mut top = TopOuter { ctx, arity };
        let mut bc = BodyCtx { dag: &mut dag, irs, env: Vec::new(), m, tup, outer: &mut top, fuel: MAX_BODY_SUBST, depth: 0 };
        match bc.value(step_body)? {
            BodyVal::Scalar(id) if !tup => vec![id],
            BodyVal::LitTuple(els) if tup && els.len() == m => els,
            BodyVal::Tuple(src, w) if tup && w == m => (0..m).map(|out| bc.dag.intern(BodyNode::Proj { src, out })).collect(),
            _ => return None,
        }
    };
    let mut compiled = compile_body_dag(&dag, &next_ids, m, None, cond, irs)?;
    let req: Vec<u32> = compiled.state_regs.iter().copied().chain(compiled.stop_raw.iter().copied()).collect();
    pin_unmentioned_regs(&mut compiled.nodes, &req, &mut compiled.nr);
    let (nodes, var_map) = canonicalize_nodes(&compiled.nodes);
    let ir = lower_tree(&nodes).ok()?;
    let (mut params, mut consts) = (vec![None; ir.width], Vec::new());
    for (i, iv) in inits.iter().enumerate() { if let Some(&cr) = var_map.get(&compiled.state_regs[i]) { match iv { InitVal::Param(p) => params[cr as usize] = Some(*p), InitVal::Nat(c) if !c.is_zero() => consts.push((cr as usize, Nat::from_biguint(c.clone()))), _ => {} } } }
    for (r, p) in compiled.inv_params { if let Some(&cr) = var_map.get(&r) { params[cr as usize] = Some(p); } }
    for (r, c) in compiled.inv_consts { if let Some(&cr) = var_map.get(&r) { if !c.is_zero() { consts.push((cr as usize, Nat::from_biguint(c))); } } }
    let stop_var = match compiled.stop_raw { None => None, Some(r) => Some(*var_map.get(&r)? as usize) };
    let out_canon: Vec<usize> = outputs.iter().map(|&o| var_map.get(&compiled.state_regs[o]).map(|&c| c as usize)).collect::<Option<_>>()?;
    let state_canon: Vec<usize> = compiled.state_regs.iter().filter_map(|r| var_map.get(r).map(|&c| c as usize)).collect();
    let final_p = post_compact_blind_v3(ir, nodes, params, consts, stop_var, out_canon, state_canon)?;
    Some(FastBlindPlan::Fused { ir: final_p.ir, nodes: final_p.nodes, params: final_p.params, consts: final_p.consts, steps, stop_var: final_p.stop_var, outputs: final_p.outputs })
}

fn resolve_var(db: u32, ctx: usize, arity: usize, env: &[FuncSlot]) -> Option<&FuncSlot> {
    ctx.checked_sub(1)?.checked_sub(db as usize).filter(|&s| s >= arity).and_then(|s| env.get(s - arity))
}
fn try_parse_loop_slot(raw: &BTerm, ctx: usize, arity: usize, irs: &[Arc<RegionIr>]) -> Option<(LoopKind, FuncSlot)> {
    if let BTerm::App(inner, pi) = raw {
        if let (Some((pw, out)), Some((kind, true))) = (extract_proj(pi), parse_loop_term(inner, ctx, arity, irs)) {
            if kind.width() == pw { return Some((kind, FuncSlot::LoopOut(out))); }
        }
    }
    let (kind, is_tup) = parse_loop_term(raw, ctx, arity, irs)?;
    let w = kind.width(); Some((kind, if is_tup { FuncSlot::LoopTuple(w) } else { FuncSlot::LoopOut(0) }))
}

/// Recognize and fuse a `Func` whose core computation is a first-order loop (`for`, `for..while`, `while`).
#[must_use]
pub fn try_fuse_loop_func(func: &Func, num_pids: usize, pid_irs: &[Arc<RegionIr>]) -> Option<FastBlindPlan> {
    if func.returns.is_empty() || num_pids > pid_irs.len() { return None; }
    let (arity, mut env, mut found_loop) = (usize::try_from(func.arity).ok()?, Vec::with_capacity(func.assigns.len()), None);
    for (i, assign) in func.assigns.iter().enumerate() {
        let ctx = arity.checked_add(i)?;
        let raw = inline_func_terms(&BTerm::from_expr_with_ctx(assign, num_pids, ctx as u64).ok()?, 0, ctx, arity, &env);
        if found_loop.is_none() { if let Some((k, s)) = try_parse_loop_slot(&raw, ctx, arity, pid_irs) { found_loop = Some(k); env.push(s); continue; } }
        let slot = match &raw {
            BTerm::App(f, pi) => match (f.as_ref(), extract_proj(pi)) {
                (BTerm::Var(db), Some((pw, out))) if matches!(resolve_var(*db, ctx, arity, &env), Some(FuncSlot::LoopTuple(w)) if *w == pw) => FuncSlot::LoopOut(out),
                _ => FuncSlot::Term(raw, ctx),
            },
            BTerm::Var(db) => match resolve_var(*db, ctx, arity, &env) { Some(FuncSlot::LoopOut(o)) => FuncSlot::LoopOut(*o), Some(FuncSlot::LoopTuple(w)) => FuncSlot::LoopTuple(*w), _ => FuncSlot::Term(raw, ctx) },
            _ => FuncSlot::Term(raw, ctx),
        };
        env.push(slot);
    }
    let (ret_ctx, mut outputs) = (arity.checked_add(func.assigns.len())?, Vec::with_capacity(func.returns.len()));
    for ret in &func.returns {
        let raw = inline_func_terms(&BTerm::from_expr_with_ctx(ret, num_pids, ret_ctx as u64).ok()?, 0, ret_ctx, arity, &env);
        if found_loop.is_none() && func.returns.len() == 1 {
            if let Some((k, s)) = try_parse_loop_slot(&raw, ret_ctx, arity, pid_irs) {
                found_loop = Some(k);
                match s { FuncSlot::LoopOut(o) => outputs.push(o), FuncSlot::LoopTuple(w) => outputs.extend(0..w), FuncSlot::Term(_, _) => unreachable!() }
                break;
            }
        }
        match &raw {
            BTerm::Var(db) => match resolve_var(*db, ret_ctx, arity, &env)? { FuncSlot::LoopOut(o) => outputs.push(*o), FuncSlot::LoopTuple(w) if func.returns.len() == 1 => outputs.extend(0..*w), _ => return None },
            BTerm::App(f, pi) => {
                let (pw, out) = extract_proj(pi)?;
                let BTerm::Var(db) = f.as_ref() else { return None };
                if !matches!(resolve_var(*db, ret_ctx, arity, &env), Some(FuncSlot::LoopTuple(w)) if *w == pw) { return None; }
                outputs.push(out);
            }
            _ => return None,
        }
    }
    match found_loop? {
        LoopKind::SinglePid { pid, inits, steps, stop_var } => compile_single_pid(pid, &inits, steps, stop_var, outputs, pid_irs),
        LoopKind::General { inits, steps, cond, step_body, tuple_state, ctx } => compile_general_loop(&inits, steps, cond, &step_body, tuple_state, ctx, arity, &outputs, pid_irs),
    }
}
