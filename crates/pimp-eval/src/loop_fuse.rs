//! First-order loop fusion (`for`, `for..while`, `while`) into zero-closure [`FastBlindPlan`]s.
//!
//! Recognizes single-PID Rules **B1/B3/B4** (`FastBlindPlan::SinglePid`) and general multi-call
//! first-order loop bodies with CPS destructuring (`FastBlindPlan::Fused`) using 4-phase
//! invariant-preserving, scratch-draining TIPL lowering. Zero floats (`0`). `wasm32`-clean.

use crate::blind_bridge::BTerm;
use crate::blind_fuse::{
    beta_reduce_mode, canonicalize_nodes, collect_spine, extract_proj, extract_stepper, is_y,
    live_rows, mentions_var, region_to_nodes, row_vars, uses_var, FastBlindPlan, StepSpec,
};
use blind_bigint::Nat;
use blind_codec::{Node as BNode, Row};
use blind_ir::{lower_tree, RegionIr};
use num_bigint::BigUint;
use num_traits::{One, Zero};
use pimp_codec::Func;
use std::{collections::{BTreeSet, HashMap, HashSet}, sync::Arc};

const MAX_BODY_SUBST: usize = 64;

#[derive(Clone)]
enum InitVal { Param(usize), Nat(BigUint) }
#[derive(Clone)]
enum CondSpec { StateVar(usize), OuterParam(usize), Nat(BigUint) }
enum LoopKind {
    SinglePid { pid: usize, inits: Vec<InitVal>, steps: StepSpec, stop_var: Option<usize> },
    General { inits: Vec<InitVal>, steps: StepSpec, cond: Option<CondSpec>, step_body: BTerm, tuple_state: bool, ctx: usize },
}
impl LoopKind {
    fn width(&self) -> usize { match self { Self::SinglePid { inits, .. } | Self::General { inits, .. } => inits.len() } }
}
enum FuncSlot { Term(BTerm, usize), LoopTuple(usize), LoopOut(usize) }

fn ord_row(s: Vec<u32>, t: Vec<u32>) -> BNode { BNode::Ordinary(Row::new(s, vec![], t)) }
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
fn peel_step_body(step: &BTerm, m: usize, tup: bool) -> Option<BTerm> {
    let BTerm::Lam(sb) = step else { return None };
    if !tup { return Some((**sb).clone()); }
    match sb.as_ref() { BTerm::App(sv, cont) if matches!(sv.as_ref(), BTerm::Var(0)) => peel_lams(cont, m).cloned(), _ => None }
}
fn extract_single_pid_step(step_t: &BTerm) -> Option<usize> {
    let BTerm::App(l, r) = step_t else { return None };
    match (l.as_ref(), r.as_ref()) {
        (BTerm::Var(1), BTerm::Pid(p)) => Some(*p),
        (BTerm::Lam(b), BTerm::Var(1)) => match b.as_ref() { BTerm::App(x, y) if matches!(x.as_ref(), BTerm::Var(0)) => if let BTerm::Pid(p) = y.as_ref() { Some(*p) } else { None }, _ => None },
        _ => None,
    }
}
fn unshift_step(step_app: &BTerm, d: u32, tup: bool) -> Option<BTerm> {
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

// --- Loop Step Body DAG Lowering (let, CPS destructuring, StepLoop, Proj) ---
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum BodyNode { StateVar(usize), OuterParam(usize), Nat(BigUint), PidCall { pid: usize, args: Vec<usize> }, StepLoop { pid: usize, timer: usize, mult_id: Option<usize>, init: Vec<usize> }, Proj { src: usize, out: usize } }
#[derive(Default)]
struct BodyDag { nodes: Vec<BodyNode>, intern: HashMap<BodyNode, usize> }
impl BodyDag { fn intern(&mut self, n: BodyNode) -> usize { if let Some(&id) = self.intern.get(&n) { return id; } let id = self.nodes.len(); self.nodes.push(n.clone()); self.intern.insert(n, id); id } }
#[derive(Clone)]
enum BodyVal { Scalar(usize), Tuple(usize, usize), LitTuple(Vec<usize>) }
struct BodyCtx<'a> { dag: &'a mut BodyDag, irs: &'a [Arc<RegionIr>], env: Vec<BodyVal>, m: usize, tup: bool, ctx: usize, arity: usize, fuel: usize }
impl BodyCtx<'_> {
    fn scalar(&mut self, t: &BTerm) -> Option<usize> { match self.value(t)? { BodyVal::Scalar(id) => Some(id), _ => None } }
    fn with_env(&mut self, vals: Vec<BodyVal>, body: &BTerm) -> Option<BodyVal> { let n = vals.len(); self.env.extend(vals); let r = self.value(body); self.env.truncate(self.env.len() - n); r }
    fn try_lit_tuple(&mut self, t: &BTerm) -> Option<Vec<usize>> {
        let BTerm::Lam(b) = t else { return None };
        let (head, args) = collect_spine(b);
        if !matches!(head, BTerm::Var(0)) || args.is_empty() || args.iter().any(|a| uses_var(a, 0)) { return None; }
        args.into_iter().map(|a| self.scalar(&a.shift(-1, 0))).collect()
    }
    fn step(&mut self, f: &BTerm, state: &BTerm) -> Option<BodyVal> {
        let (pid, timer, mult) = match f {
            BTerm::App(c, s) => if let Some((p, m)) = extract_stepper(s) { (p, self.scalar(c)?, m) }
                else if let (BTerm::Nat(n), BTerm::App(c2, s2)) = (c.as_ref(), s.as_ref()) { let (p, m) = extract_stepper(s2)?; (p, self.scalar(c2)?, n * m) } else { return None },
            BTerm::Lam(_) => { let (p, m) = extract_stepper(f)?; (p, self.dag.intern(BodyNode::Nat(m)), BigUint::one()) }
            _ => return None,
        };
        let w = self.irs.get(pid)?.width;
        let init = match self.value(state)? { BodyVal::LitTuple(e) if e.len() == w => e, BodyVal::Tuple(s, tw) if tw == w => (0..w).map(|o| self.dag.intern(BodyNode::Proj { src: s, out: o })).collect(), _ => return None };
        let mult_id = (!mult.is_one()).then(|| self.dag.intern(BodyNode::Nat(mult)));
        Some(BodyVal::Tuple(self.dag.intern(BodyNode::StepLoop { pid, timer, mult_id, init }), w))
    }
    fn value(&mut self, term: &BTerm) -> Option<BodyVal> {
        match term {
            BTerm::Var(db) => {
                let (d, llen) = (*db as usize, self.env.len());
                if d < llen { return Some(self.env[llen - 1 - d].clone()); }
                let rem = d - llen;
                let outer = |odb: usize| (odb < self.ctx).then(|| self.ctx - 1 - odb).filter(|&s| s < self.arity);
                if !self.tup {
                    if rem == 0 { Some(BodyVal::Scalar(self.dag.intern(BodyNode::StateVar(0)))) } else { outer(rem - 1).map(|s| BodyVal::Scalar(self.dag.intern(BodyNode::OuterParam(s)))) }
                } else if rem < self.m { Some(BodyVal::Scalar(self.dag.intern(BodyNode::StateVar(self.m - 1 - rem)))) }
                else if rem == self.m { Some(BodyVal::LitTuple((0..self.m).map(|i| self.dag.intern(BodyNode::StateVar(i))).collect())) }
                else { outer(rem - (self.m + 1)).map(|s| BodyVal::Scalar(self.dag.intern(BodyNode::OuterParam(s)))) }
            }
            BTerm::Nat(c) => Some(BodyVal::Scalar(self.dag.intern(BodyNode::Nat(c.clone())))),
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
                self.step(f, x)
            }
            _ => None,
        }
    }
}

// --- 4-Phase Invariant-Preserving Scratch-Draining TIPL Lowering ---
fn collect_all_regs(nodes: &[BNode], out: &mut BTreeSet<u32>) {
    for n in nodes {
        for v in row_vars(match n { BNode::Ordinary(r) => r, BNode::Call { header, .. } => header }) { out.insert(v); }
        if let BNode::Call { body, .. } = n { collect_all_regs(body, out); }
    }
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
        let mut bc = BodyCtx { dag: &mut dag, irs, env: Vec::new(), m, tup, ctx, arity, fuel: MAX_BODY_SUBST };
        match bc.value(step_body)? {
            BodyVal::Scalar(id) if !tup => vec![id],
            BodyVal::LitTuple(els) if tup && els.len() == m => els,
            BodyVal::Tuple(src, w) if tup && w == m => (0..m).map(|out| bc.dag.intern(BodyNode::Proj { src, out })).collect(),
            _ => return None,
        }
    };
    let (n, mut reach, mut stack, mut uses) = (dag.nodes.len(), vec![false; dag.nodes.len()], next_ids.clone(), vec![0usize; dag.nodes.len()]);
    while let Some(id) = stack.pop() {
        if reach[id] { continue; }
        reach[id] = true;
        match &dag.nodes[id] {
            BodyNode::PidCall { args, .. } => for &a in args { uses[a] += 1; stack.push(a); },
            BodyNode::StepLoop { timer, mult_id, init, .. } => { uses[*timer] += 1; stack.push(*timer); if let Some(mid) = *mult_id { uses[mid] += 1; stack.push(mid); } for &a in init { uses[a] += 1; stack.push(a); } }
            BodyNode::Proj { src, .. } => stack.push(*src),
            _ => {}
        }
    }
    for &id in &next_ids { uses[id] += 1; }
    let (state_regs, mut nr): (Vec<u32>, u32) = ((0..m as u32).collect(), m as u32);
    let (mut inv_params, mut inv_consts, mut inv_baks) = (Vec::new(), Vec::new(), Vec::new());
    let (mut p_inv, mut c_inv) = (HashMap::new(), HashMap::new());
    let (mut cur, mut tuple_regs, mut em) = (vec![None; n], vec![Vec::new(); n], Vec::new());
    // Step 1 & 2: Allocate state_regs & invariant regs + prologue splits (inv_r || use_r, bak_r)
    for id in 0..n {
        if !reach[id] { continue; }
        let inv_r = match &dag.nodes[id] {
            BodyNode::StateVar(i) => { cur[id] = Some(state_regs[*i]); continue; }
            BodyNode::OuterParam(p) => *p_inv.entry(*p).or_insert_with(|| { let r = nr; nr += 1; inv_params.push((r, *p)); r }),
            BodyNode::Nat(c) if !c.is_zero() => *c_inv.entry(c.clone()).or_insert_with(|| { let r = nr; nr += 1; inv_consts.push((r, c.clone())); r }),
            _ => continue,
        };
        let (use_r, bak_r) = (nr, nr + 1); nr += 2;
        em.push(ord_row(vec![inv_r], vec![use_r, bak_r])); inv_baks.push((inv_r, bak_r)); cur[id] = Some(use_r);
    }
    let stop_raw: Option<u32> = match cond {
        None => None,
        Some(CondSpec::StateVar(g)) => Some(state_regs[g]),
        Some(CondSpec::OuterParam(p)) => Some(*p_inv.entry(p).or_insert_with(|| { let r = nr; nr += 1; inv_params.push((r, p)); r })),
        Some(CondSpec::Nat(c)) if c.is_zero() => { let r = nr; nr += 1; Some(r) }
        Some(CondSpec::Nat(c)) => Some(*c_inv.entry(c.clone()).or_insert_with(|| { let r = nr; nr += 1; inv_consts.push((r, c)); r })),
    };
    // Step 3: Emit body DAG nodes
    let take = |id: usize, dag: &BodyDag, uses: &mut [usize], cur: &mut [Option<u32>], nr: &mut u32, em: &mut Vec<BNode>| -> u32 {
        uses[id] -= 1;
        if matches!(&dag.nodes[id], BodyNode::Nat(c) if c.is_zero()) { let r = *nr; *nr += 1; return r; }
        let v = cur[id].expect("body scalar reg assigned");
        if uses[id] == 0 { v } else { let (cp, kp) = (*nr, *nr + 1); *nr += 2; em.push(ord_row(vec![v], vec![cp, kp])); cur[id] = Some(kp); cp }
    };
    for id in 0..n {
        if !reach[id] { continue; }
        match &dag.nodes[id] {
            BodyNode::PidCall { pid, args } => { let regs: Vec<u32> = args.iter().map(|&a| take(a, &dag, &mut uses, &mut cur, &mut nr, &mut em)).collect(); em.extend(region_to_nodes(&irs[*pid], &|lv| regs[lv as usize])); tuple_regs[id] = regs; }
            BodyNode::StepLoop { pid, timer, mult_id, init } => {
                let (t, regs) = (take(*timer, &dag, &mut uses, &mut cur, &mut nr, &mut em), init.iter().map(|&a| take(a, &dag, &mut uses, &mut cur, &mut nr, &mut em)).collect::<Vec<_>>());
                let body = region_to_nodes(&irs[*pid], &|lv| regs[lv as usize]);
                let node = match *mult_id {
                    None => BNode::Call { header: Row::new(vec![t], vec![], vec![]), body },
                    Some(mid) => { let (mv, mr, mb) = (take(mid, &dag, &mut uses, &mut cur, &mut nr, &mut em), nr, nr + 1); nr += 2; BNode::Call { header: Row::new(vec![t], vec![], vec![]), body: vec![ord_row(vec![mv], vec![mr, mb]), ord_row(vec![mb], vec![mv]), BNode::Call { header: Row::new(vec![mr], vec![], vec![]), body }] } }
                };
                em.push(node); tuple_regs[id] = regs;
            }
            BodyNode::Proj { src, out } => cur[id] = Some(tuple_regs[*src][*out]),
            _ => {}
        }
    }
    let next_regs: Vec<u32> = next_ids.iter().map(|&id| take(id, &dag, &mut uses, &mut cur, &mut nr, &mut em)).collect();
    // Step 4: Body dead-code pruning BEFORE epilogue (strips dead PidCall outputs like q in $divmod)
    em = live_rows(&em, &next_regs.iter().copied().chain(inv_baks.iter().map(|&(_, b)| b)).collect()).0;
    // Step 5: 4-Phase Epilogue (NEVER run live_rows after adding Phase 2 drains!)
    let (mut moved, mut fixed) = (Vec::new(), HashSet::new());
    for i in 0..m { if next_regs[i] == state_regs[i] { fixed.insert(state_regs[i]); } else { let tmp = nr; nr += 1; em.push(ord_row(vec![next_regs[i]], vec![tmp])); moved.push((i, tmp)); } }
    let mut all_regs = BTreeSet::new();
    collect_all_regs(&em, &mut all_regs);
    for &(i, _) in &moved { all_regs.insert(state_regs[i]); }
    let mut keep: HashSet<u32> = fixed;
    keep.extend(inv_params.iter().map(|&(r, _)| r).chain(inv_consts.iter().map(|&(r, _)| r)).chain(inv_baks.iter().map(|&(_, b)| b)).chain(moved.iter().map(|&(_, t)| t)));
    if let Some(sr) = stop_raw { if !moved.iter().any(|&(i, _)| state_regs[i] == sr) { keep.insert(sr); } }
    for r in all_regs { if !keep.contains(&r) { em.push(ord_row(vec![r], vec![])); } }
    for &(i, tmp) in &moved { em.push(ord_row(vec![tmp], vec![state_regs[i]])); }
    for &(inv_r, bak_r) in &inv_baks { em.push(ord_row(vec![bak_r], vec![inv_r])); }
    // Step 6 & 7: Pin unmentioned state/stop regs, canonicalize, lower, assemble FastBlindPlan::Fused
    for &r in state_regs.iter().chain(stop_raw.iter()) { if !mentions_var(&em, r) { em.push(ord_row(vec![r, nr], vec![])); nr += 1; } }
    let (nodes, var_map) = canonicalize_nodes(&em);
    let ir = lower_tree(&nodes).ok()?;
    let (mut params, mut consts) = (vec![None; ir.width], Vec::new());
    for (i, iv) in inits.iter().enumerate() { if let Some(&cr) = var_map.get(&state_regs[i]) { match iv { InitVal::Param(p) => params[cr as usize] = Some(*p), InitVal::Nat(c) if !c.is_zero() => consts.push((cr as usize, Nat::from_biguint(c.clone()))), _ => {} } } }
    for (r, p) in inv_params { if let Some(&cr) = var_map.get(&r) { params[cr as usize] = Some(p); } }
    for (r, c) in inv_consts { if let Some(&cr) = var_map.get(&r) { if !c.is_zero() { consts.push((cr as usize, Nat::from_biguint(c))); } } }
    let stop_var = match stop_raw { None => None, Some(r) => Some(*var_map.get(&r)? as usize) };
    Some(FastBlindPlan::Fused { ir, nodes, params, consts, steps, stop_var, outputs: outputs.iter().map(|&o| var_map.get(&state_regs[o]).map(|&c| c as usize)).collect::<Option<_>>()? })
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::blind_bridge::{bterm_to_expr, default_pool, BlindStats};
    use crate::blind_fuse::{eval_fast_plan, eval_fast_plan_status, try_fuse_func_to_plan, DEFAULT_UNBOUNDED_HORIZON};
    use crate::eval::EvalStatus;
    use pimp_codec::Expr;
    fn ord(s: &[u32], g: &[u32], t: &[u32]) -> BNode { BNode::Ordinary(Row::new(s, g, t)) }
    fn call(t: u32, g: &[u32], body: Vec<BNode>) -> BNode { BNode::Call { header: Row::new(&[t][..], g, &[][..]), body } }
    fn big(n: u64) -> BigUint { BigUint::from(n) }
    fn nat(n: u64) -> BTerm { BTerm::Nat(big(n)) }
    fn app(l: BTerm, r: BTerm) -> BTerm { BTerm::app(l, r) }
    fn lam(b: BTerm) -> BTerm { BTerm::lam(b) }
    fn v(i: u32) -> BTerm { BTerm::Var(i) }
    fn proj(w: usize, o: usize) -> BTerm { (0..w).fold(v((w - 1 - o) as u32), |t, _| lam(t)) }
    fn tup(els: Vec<BTerm>) -> BTerm { lam(els.into_iter().fold(v(0), |a, e| app(a, e.shift(1, 0)))) }
    fn y_comb() -> BTerm { let h = lam(app(v(1), app(v(0), v(0)))); lam(app(h.clone(), h)) }
    fn cpid(p: usize, args: Vec<BTerm>) -> BTerm { args.into_iter().fold(BTerm::Pid(p), app) }
    fn open(t: BTerm, p: usize, ctx: usize) -> Expr { let mut e = bterm_to_expr(&(0..ctx).fold(t, |a, _| lam(a)), p).unwrap(); e.nodes[0].k -= ctx as u64; e }
    fn add_fn(p: usize) -> BTerm { lam(lam(app(cpid(p, vec![v(1), nat(0), v(0)]), proj(3, 1)))) }
    fn divmod_raw(p: usize, n: BTerm, d: BTerm) -> BTerm { cpid(p, vec![n, nat(0), nat(0), nat(1), d, nat(0), nat(1), nat(0), nat(0), nat(0), nat(0), nat(0)]) }
    fn ir_add() -> Arc<RegionIr> { lower_tree(&[ord(&[0], &[], &[1]), ord(&[2], &[], &[1])]).unwrap() }
    fn ir_divmod() -> Arc<RegionIr> { lower_tree(&[ord(&[0], &[], &[1, 2]), call(2, &[3], vec![ord(&[1, 4], &[], &[5]), ord(&[6], &[], &[7, 8]), ord(&[8], &[], &[6]), ord(&[7], &[4], &[9]), ord(&[5], &[4], &[1, 10]), ord(&[5], &[], &[4]), ord(&[10], &[], &[4]), ord(&[3], &[], &[9]), ord(&[7], &[], &[3, 11])])]).unwrap() }
    fn ir_collatz() -> Arc<RegionIr> { lower_tree(&[ord(&[0], &[1], &[2]), ord(&[2, 3], &[], &[1]), ord(&[0], &[3], &[2, 4]), ord(&[4], &[1, 2], &[0]), ord(&[1, 2], &[], &[0, 3])]).unwrap() }
    fn ir_cd() -> Arc<RegionIr> { lower_tree(&[ord(&[0, 1], &[], &[2]), ord(&[2], &[], &[1]), ord(&[1], &[], &[2]), ord(&[2], &[], &[1, 3])]).unwrap() }

    #[test] fn test1_multi_call_add_fib_fuses_to_single_tn_call() {
        let (irs, mut pool) = (vec![ir_add()], default_pool());
        let step = lam(app(v(0), lam(lam(app(lam(tup(vec![v(1), v(0)])), app(app(add_fn(0), v(1)), v(0)))))));
        let func = Func { arity: 1, assigns: vec![open(app(app(v(0), step), tup(vec![nat(0), nat(1)])), 1, 1), open(app(v(0), proj(2, 0)), 1, 2), open(app(v(1), proj(2, 1)), 1, 3)], returns: vec![open(v(1), 1, 4)] };
        let plan = try_fuse_func_to_plan(&func, 1, &irs).unwrap();
        assert!(matches!(plan, FastBlindPlan::Fused { steps: StepSpec::Param(0), stop_var: None, .. }));
        for (n, exp) in [(0u64, "0"), (10, "55"), (100, "354224848179261915075")] {
            let mut st = BlindStats::default();
            assert_eq!(eval_fast_plan(&plan, &[big(n)], &mut pool, &mut st).unwrap(), vec![exp.parse().unwrap()]);
            if n > 0 { assert_eq!((st.blind_calls, st.blind_tn_calls), (1, 1)); }
        }
        let mut st = BlindStats::default();
        assert_eq!((eval_fast_plan(&plan, &[big(1000)], &mut pool, &mut st).unwrap()[0].to_string().len(), st.blind_calls, st.blind_tn_calls), (209, 1, 1));
    }
    #[test] fn test2_while_gcd_cps_divmod_single_call() {
        let (irs, mut pool) = (vec![ir_divmod()], default_pool());
        let step = lam(app(v(0), lam(lam(app(divmod_raw(0, v(1), v(0)), (0..12).fold(tup(vec![v(12), v(10)]), |t, _| lam(t)))))));
        let rec = lam(lam(app(app(app(v(0), proj(2, 1)), lam(app(v(2), app(step.shift(3, 0), v(1))))), v(0))));
        let func = Func { arity: 2, assigns: vec![open(app(app(y_comb(), rec), tup(vec![v(1), v(0)])), 1, 2), open(app(v(0), proj(2, 0)), 1, 3), open(app(v(1), proj(2, 1)), 1, 4)], returns: vec![open(v(1), 1, 5)] };
        let plan = try_fuse_func_to_plan(&func, 1, &irs).unwrap();
        assert!(matches!(plan, FastBlindPlan::Fused { steps: StepSpec::Unbounded, stop_var: Some(_), .. }));
        for ((a, b), (exp, calls)) in [((48, 18), (6, 1)), ((1071, 462), (21, 1)), ((48, 0), (48, 0))] {
            let mut st = BlindStats::default();
            assert_eq!((eval_fast_plan(&plan, &[big(a), big(b)], &mut pool, &mut st).unwrap(), st.blind_calls), (vec![big(exp)], calls));
        }
    }
    #[test] fn test3_single_pid_rule_b3_collatz_exact_steps() {
        let (irs, mut pool, mut st) = (vec![ir_collatz()], default_pool(), BlindStats::default());
        let gstep = lam(app(app(app(v(0), proj(5, 2)), lam(app(v(1), BTerm::Pid(0)))), v(0)));
        let mut assigns = vec![open(app(app(v(0), gstep), tup(vec![nat(0), nat(1), v(1), nat(0), nat(0)])), 1, 2)];
        for i in 0..5 { assigns.push(open(app(v(i as u32), proj(5, i)), 1, 3 + i)); }
        let plan = try_fuse_func_to_plan(&Func { arity: 2, assigns, returns: (0..5).map(|i| open(v((4 - i) as u32), 1, 8)).collect() }, 1, &irs).unwrap();
        assert!(matches!(plan, FastBlindPlan::SinglePid { steps: StepSpec::Param(1), stop_var: Some(2), .. }));
        assert_eq!(eval_fast_plan(&plan, &[big(27), big(1_000_000_000_000)], &mut pool, &mut st).unwrap(), vec![big(14), big(0), big(0), big(1), big(0)]);
        assert_eq!((st.blind_calls, st.blind_tn_calls, st.total_logical_steps), (1, 1, big(14)));
    }
    #[test] fn test4_single_pid_rule_b4_countdown_halt_and_never() {
        let (irs, mut pool, mut s1, mut s2) = (vec![ir_cd()], default_pool(), BlindStats::default(), BlindStats::default());
        let mk = |g| { let rec = lam(lam(app(app(app(v(0), proj(4, g)), lam(app(v(2), app(v(1), BTerm::Pid(0))))), v(0)))); Func { arity: 1, assigns: vec![open(app(app(y_comb(), rec), tup(vec![v(0), nat(1), nat(0), nat(0)])), 1, 1), open(app(v(0), proj(4, 3)), 1, 2)], returns: vec![open(v(0), 1, 3)] } };
        let p_halt = try_fuse_func_to_plan(&mk(0), 1, &irs).unwrap();
        assert!(matches!(p_halt, FastBlindPlan::SinglePid { steps: StepSpec::Unbounded, stop_var: Some(0), .. }));
        assert_eq!((eval_fast_plan_status(&p_halt, &[big(50)], &mut pool, &mut s1, DEFAULT_UNBOUNDED_HORIZON).unwrap(), s1.blind_calls, s1.total_logical_steps), ((vec![big(50)], EvalStatus::NormalForm), 1, big(50)));
        let p_never = try_fuse_func_to_plan(&mk(1), 1, &irs).unwrap();
        assert_eq!((eval_fast_plan_status(&p_never, &[big(50)], &mut pool, &mut s2, DEFAULT_UNBOUNDED_HORIZON).unwrap().1, s2.blind_calls), (EvalStatus::NonTerminating, 1));
    }
    #[test] fn test5_cyclic_swap_dup_return_and_outer_invariant_param() {
        let (irs, mut pool) = (vec![ir_add()], default_pool());
        let swap_g = lam(app(app(v(3), lam(app(lam(app(v(0), lam(lam(tup(vec![v(0), v(1)]))))).shift(2, 0), v(1)))), v(0)));
        let sp = try_fuse_func_to_plan(&Func { arity: 3, assigns: vec![open(app(app(nat(1), swap_g), tup(vec![v(1), v(0)])), 1, 3), open(app(v(0), proj(2, 0)), 1, 4), open(app(v(1), proj(2, 1)), 1, 5)], returns: vec![open(v(1), 1, 6), open(v(0), 1, 6)] }, 1, &irs).unwrap();
        let (mut st1, mut st0, mut st_d, mut st_m) = (BlindStats::default(), BlindStats::default(), BlindStats::default(), BlindStats::default());
        assert_eq!((eval_fast_plan(&sp, &[big(1), big(10), big(20)], &mut pool, &mut st1).unwrap(), st1.blind_calls), (vec![big(20), big(10)], 1));
        assert_eq!((eval_fast_plan(&sp, &[big(0), big(10), big(20)], &mut pool, &mut st0).unwrap(), st0.blind_calls), (vec![big(10), big(20)], 0));
        let dp = try_fuse_func_to_plan(&Func { arity: 3, assigns: vec![open(app(app(v(2), lam(app(v(0), lam(lam(tup(vec![v(0), v(0)])))))), tup(vec![v(1), v(0)])), 1, 3)], returns: vec![open(app(v(0), proj(2, 0)), 1, 4), open(app(v(0), proj(2, 1)), 1, 4)] }, 1, &irs).unwrap();
        assert_eq!((eval_fast_plan(&dp, &[big(5), big(11), big(7)], &mut pool, &mut st_d).unwrap(), st_d.blind_calls), (vec![big(7), big(7)], 1));
        let mp = try_fuse_func_to_plan(&Func { arity: 2, assigns: vec![open(app(app(v(1), lam(app(app(add_fn(0), v(0)), v(1)))), nat(0)), 1, 2)], returns: vec![open(v(0), 1, 3)] }, 1, &irs).unwrap();
        assert_eq!((eval_fast_plan(&mp, &[big(12345), big(6789)], &mut pool, &mut st_m).unwrap(), st_m.blind_calls, st_m.blind_tn_calls), (vec![big(12345 * 6789)], 1, 1));
    }
}
