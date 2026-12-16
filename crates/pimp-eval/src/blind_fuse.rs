//! First-order `PEID`/`PFID -> RegionIr/PID` fusion & zero-closure [`FastBlindPlan`] evaluator.
//! Zero floats (`0` floats). `wasm32`-clean.

use crate::blind_bridge::{BTerm, BlindStats};
use crate::eval::EvalStatus;
use blind_bigint::Nat;
use blind_codec::{encode, CodecError, Limits, Node as BNode, Row};
use blind_core::{Pool, StopResult};
use blind_ir::{lower_tree, prune_cone_dead_ops, CompactOp, RegionIr, RegionItem, MAX_PRUNE_VARS};
use num_bigint::BigUint;
use num_traits::{One, ToPrimitive, Zero};
use pimp_codec::{Expr, Func};
use std::{collections::{HashMap, HashSet}, sync::Arc};

const MAX_BETA_STEPS: usize = 2048;
const MAX_BETA_NODES: usize = 4096;
/// Default tick horizon (`2^60`) for unbounded `StepSpec::Unbounded` plans.
pub const DEFAULT_UNBOUNDED_HORIZON: u64 = 1u64 << 60;

/// Resolved tick count specification for [`FastBlindPlan`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StepSpec { One, Literal(BigUint), Param(usize), MultParam { param: usize, mult: BigUint }, Unbounded }

/// Zero-closure compiled `Blind::Pool` execution plan for a first-order `Expr` or `Func`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FastBlindPlan {
    SinglePid { ir: Arc<RegionIr>, params: Vec<Option<usize>>, consts: Vec<(usize, Nat)>, steps: StepSpec, stop_var: Option<usize>, outputs: Vec<usize> },
    Fused { ir: Arc<RegionIr>, nodes: Vec<BNode>, params: Vec<Option<usize>>, consts: Vec<(usize, Nat)>, steps: StepSpec, stop_var: Option<usize>, outputs: Vec<usize> },
}

fn map_row(s: &[u32], g: &[u32], t: &[u32], f: &dyn Fn(u32) -> u32) -> Row {
    Row::new(s.iter().map(|&v| f(v)).collect::<Vec<_>>(), g.iter().map(|&v| f(v)).collect::<Vec<_>>(), t.iter().map(|&v| f(v)).collect::<Vec<_>>())
}

/// Reconstruct remapped `blind_codec::Node` AST from a canonical [`RegionIr`] recursively.
#[must_use]
pub fn region_to_nodes(ir: &RegionIr, map_var: &impl Fn(u32) -> u32) -> Vec<BNode> {
    fn go(ir: &RegionIr, m: &dyn Fn(u32) -> u32) -> Vec<BNode> {
        let mut out = Vec::new();
        for item in &ir.items {
            match item {
                RegionItem::FlatBlock(ops) => out.extend(ops.iter().map(|op| BNode::Ordinary(map_row(op.src_slice(), op.guard_slice(), op.target_slice(), m)))),
                RegionItem::CallNode { timer, guard, counter, child, local_to_parent } => out.push(BNode::Call { header: Row::new(vec![m(*timer)], guard.map(m).into_iter().collect::<Vec<_>>(), counter.map(m).into_iter().collect::<Vec<_>>()), body: go(child, &|lv| m(local_to_parent[lv as usize])) }),
            }
        }
        out
    }
    go(ir, map_var)
}

/// Lazily encode a [`FastBlindPlan`] into its canonical `Blind` `PID` (on-demand only).
pub fn compile_plan_to_pid(plan: &FastBlindPlan) -> Result<BigUint, CodecError> {
    match plan { FastBlindPlan::Fused { nodes, .. } => Ok(encode(nodes, &Limits::default())?.0.to_biguint()), FastBlindPlan::SinglePid { ir, .. } => Ok(encode(&region_to_nodes(ir, &|v| v), &Limits::default())?.0.to_biguint()) }
}

/// Execute a [`FastBlindPlan`] with zero lambda closures, returning exact outputs and [`EvalStatus`].
pub fn eval_fast_plan_status(plan: &FastBlindPlan, args: &[BigUint], pool: &mut Pool, stats: &mut BlindStats, horizon: u64) -> Result<(Vec<BigUint>, EvalStatus), String> {
    let (ir, params, consts, step_spec, stop_var, outputs) = match plan {
        FastBlindPlan::SinglePid { ir, params, consts, steps, stop_var, outputs } | FastBlindPlan::Fused { ir, params, consts, steps, stop_var, outputs, .. } => (ir, params, consts, steps, *stop_var, outputs),
    };
    let read_outs = |regs: &[Nat]| -> Vec<BigUint> { outputs.iter().map(|&o| regs[o].to_biguint()).collect() };
    let mut init = vec![Nat::ZERO; ir.width];
    for (reg, slot) in params.iter().enumerate() {
        if let Some(i) = *slot { let v = args.get(i).ok_or_else(|| format!("missing arg #{i}"))?; if reg < init.len() { init[reg] = Nat::from_biguint(v.clone()); } }
    }
    for (reg, val) in consts { if *reg < init.len() { init[*reg] = val.clone(); } }
    if let Some(g) = stop_var {
        if g >= ir.width { return Err(format!("stop_var {g} out of range for width {}", ir.width)); }
        if init[g].is_zero() { return Ok((read_outs(&init), EvalStatus::NormalForm)); }
    }
    if matches!(step_spec, StepSpec::Unbounded) {
        let g = stop_var.ok_or_else(|| "unbounded FastBlindPlan requires stop_var".to_owned())?;
        let sr = pool.first_zero_until(ir, &init, &Nat::from(horizon), g).map_err(|e| format!("blind first_zero_until fast plan: {e}"))?;
        stats.blind_calls += 1; stats.blind_tn_calls += 1;
        return match sr {
            StopResult::Found(t) => {
                let vals = if t.is_zero() { read_outs(&init) } else { read_outs(&pool.evaluate(ir, &init, &t, None).map_err(|e| format!("blind evaluate fast plan at stop: {e}"))?.values) };
                stats.total_logical_steps += t.to_biguint(); Ok((vals, EvalStatus::NormalForm))
            }
            StopResult::Never => Ok((read_outs(&init), EvalStatus::NonTerminating)),
            StopResult::UpTo(t) => { stats.total_logical_steps += t.to_biguint(); Ok((read_outs(&init), EvalStatus::StepLimit)) }
        };
    }
    let steps = match step_spec {
        StepSpec::One => BigUint::one(), StepSpec::Literal(n) => n.clone(),
        StepSpec::Param(p) => args.get(*p).ok_or_else(|| format!("missing step arg #{p}"))?.clone(),
        StepSpec::MultParam { param, mult } => args.get(*param).ok_or_else(|| format!("missing step arg #{param}"))? * mult,
        StepSpec::Unbounded => unreachable!(),
    };
    if steps.is_zero() { return Ok((read_outs(&init), EvalStatus::NormalForm)); }
    if stop_var.is_none() && init.iter().all(Nat::is_zero) { stats.zero_shortcuts += 1; stats.total_logical_steps += &steps; return Ok((vec![BigUint::zero(); outputs.len()], EvalStatus::NormalForm)); }
    let res = pool.evaluate(ir, &init, &Nat::from_biguint(steps.clone()), stop_var).map_err(|e| format!("blind evaluate fast plan: {e}"))?;
    stats.blind_calls += 1;
    if steps.is_one() && stop_var.is_none() { stats.blind_t1_calls += 1; } else { stats.blind_tn_calls += 1; }
    stats.total_logical_steps += res.steps.to_biguint();
    Ok((read_outs(&res.values), EvalStatus::NormalForm))
}

/// Execute a [`FastBlindPlan`] with zero lambda closures in at most 1 `Blind::Pool` call.
pub fn eval_fast_plan(plan: &FastBlindPlan, args: &[BigUint], pool: &mut Pool, stats: &mut BlindStats) -> Result<Vec<BigUint>, String> {
    let (vals, status) = eval_fast_plan_status(plan, args, pool, stats, DEFAULT_UNBOUNDED_HORIZON)?;
    if status == EvalStatus::NormalForm { Ok(vals) } else { Err(format!("fast plan did not reach NormalForm: {status:?}")) }
}

// --- 3-pass TIPL optimizer: backward liveness, move coalescing, flat L0 cone pruning ---
pub(crate) fn row_vars(r: &Row) -> impl Iterator<Item = u32> + '_ { r.sources.iter().chain(r.guards.iter()).chain(r.targets.iter()).copied() }
pub(crate) fn mentions_var(nodes: &[BNode], v: u32) -> bool {
    nodes.iter().any(|n| match n { BNode::Ordinary(r) => row_vars(r).any(|x| x == v), BNode::Call { header, body } => row_vars(header).any(|x| x == v) || mentions_var(body, v) })
}
fn map_nodes(nodes: &[BNode], f: &dyn Fn(u32) -> u32) -> Vec<BNode> {
    nodes.iter().map(|n| match n {
        BNode::Ordinary(r) => BNode::Ordinary(map_row(&r.sources, &r.guards, &r.targets, f)),
        BNode::Call { header: r, body } => BNode::Call { header: map_row(&r.sources, &r.guards, &r.targets, f), body: map_nodes(body, f) },
    }).collect()
}
pub(crate) fn live_rows(nodes: &[BNode], post_live: &HashSet<u32>) -> (Vec<BNode>, HashSet<u32>) {
    let (mut live, mut rev) = (post_live.clone(), Vec::with_capacity(nodes.len()));
    for node in nodes.iter().rev() {
        match node {
            BNode::Ordinary(r) => {
                let tgts: Vec<u32> = r.targets.iter().copied().filter(|t| live.contains(t)).collect();
                if tgts.is_empty() && !r.sources.iter().any(|s| live.contains(s)) { continue; }
                let (s, g): (Vec<u32>, Vec<u32>) = (r.sources.iter().copied().collect(), r.guards.iter().copied().collect());
                if s.len() == 1 && g.is_empty() && tgts.is_empty() { live.remove(&s[0]); } else { live.extend(s.iter().chain(g.iter()).copied()); }
                rev.push(BNode::Ordinary(Row::new(s, g, tgts)));
            }
            BNode::Call { header, body } => {
                let tgts: Vec<u32> = header.targets.iter().copied().filter(|t| live.contains(t)).collect();
                let mut ll = live.clone(); ll.extend(header.guards.iter().copied());
                let (pb, bpre) = loop { let (pb, pre) = live_rows(body, &ll); let prev = ll.len(); ll.extend(pre.iter().copied()); if ll.len() == prev { break (pb, pre); } };
                let hdr = Row::new(header.sources.clone(), header.guards.clone(), tgts);
                if pb.is_empty() {
                    if !hdr.targets.is_empty() || live.contains(&header.sources[0]) { live.extend(hdr.sources.iter().chain(hdr.guards.iter()).copied()); rev.push(BNode::Ordinary(hdr)); }
                } else { live.extend(bpre); live.extend(hdr.sources.iter().chain(hdr.guards.iter()).copied()); rev.push(BNode::Call { header: hdr, body: pb }); }
            }
        }
    }
    rev.reverse(); (rev, live)
}
fn coalesce_moves(nodes: &mut Vec<BNode>, outputs: &mut [u32], init_vars: &HashSet<u32>) {
    while nodes.len() > 1 {
        let Some((idx, a, b)) = nodes.iter().enumerate().find_map(|(i, n)| match n {
            BNode::Ordinary(r) if r.sources.len() == 1 && r.guards.is_empty() && r.targets.len() == 1 => {
                let (a, b) = (r.sources[0], r.targets[0]);
                (a != b && !outputs.contains(&a) && !init_vars.contains(&b) && !mentions_var(&nodes[..i], b) && !mentions_var(&nodes[i + 1..], a)).then_some((i, a, b))
            }
            _ => None,
        }) else { break };
        nodes.remove(idx);
        let tail = map_nodes(&nodes[idx..], &|v| if v == b { a } else { v });
        nodes.splice(idx.., tail);
        for o in outputs.iter_mut() { if *o == b { *o = a; } }
    }
}
fn cone_prune_flat(nodes: &mut Vec<BNode>) -> bool {
    if nodes.is_empty() || !nodes.iter().all(|n| matches!(n, BNode::Ordinary(_))) { return false; }
    let (mut orig, mut map, mut ops) = (Vec::new(), HashMap::new(), Vec::with_capacity(nodes.len()));
    for n in nodes.iter() {
        let BNode::Ordinary(r) = n else { unreachable!() };
        let mut reg = |v: u32| *map.entry(v).or_insert_with(|| { let id = orig.len() as u32; orig.push(v); id });
        ops.push(CompactOp::from_slices(&r.sources.iter().map(|&v| reg(v)).collect::<Vec<_>>(), &r.guards.iter().map(|&v| reg(v)).collect::<Vec<_>>(), &r.targets.iter().map(|&v| reg(v)).collect::<Vec<_>>()));
    }
    if orig.len() > MAX_PRUNE_VARS { return false; }
    let rep = prune_cone_dead_ops(&ops, orig.len());
    if !rep.complete || rep.dead_op_indices.is_empty() { return false; }
    *nodes = rep.ops.iter().map(|op| BNode::Ordinary(map_row(op.src_slice(), op.guard_slice(), op.target_slice(), &|v| orig[v as usize]))).collect();
    true
}
/// Run the 3-pass TIPL optimizer (liveness, single-use move coalescing, flat L0 cone pruning).
pub fn optimize_fused_nodes(nodes: &mut Vec<BNode>, outputs: &mut [u32], init_vars: &HashSet<u32>) {
    *nodes = live_rows(nodes, &outputs.iter().copied().collect()).0;
    coalesce_moves(nodes, outputs, init_vars);
    if cone_prune_flat(nodes) { *nodes = live_rows(nodes, &outputs.iter().copied().collect()).0; }
}

// --- Pure-symbolic BTerm normalization & first-order pattern recognition ---
pub(crate) fn is_y(t: &BTerm) -> bool {
    let half = |h: &BTerm| matches!(h, BTerm::Lam(b) if matches!(b.as_ref(), BTerm::App(f, xx)
        if matches!(f.as_ref(), BTerm::Var(1)) && matches!(xx.as_ref(), BTerm::App(a, c) if matches!((a.as_ref(), c.as_ref()), (BTerm::Var(0), BTerm::Var(0))))));
    matches!(t, BTerm::Lam(b) if matches!(b.as_ref(), BTerm::App(l, r) if half(l) && half(r)))
}
pub(crate) fn uses_var(t: &BTerm, tgt: u32) -> bool {
    match t { BTerm::Var(v) => *v == tgt, BTerm::Lam(b) => uses_var(b, tgt + 1), BTerm::App(l, r) => uses_var(l, tgt) || uses_var(r, tgt), _ => false }
}
pub(crate) fn collect_spine(mut t: &BTerm) -> (&BTerm, Vec<&BTerm>) {
    let mut args = Vec::new(); while let BTerm::App(l, r) = t { args.push(r.as_ref()); t = l; } args.reverse(); (t, args)
}
fn extract_lam_pipeline(term: &BTerm) -> Option<(Option<usize>, BigUint)> {
    match term {
        BTerm::Var(0) => Some((None, BigUint::zero())),
        BTerm::App(lhs, rhs) => {
            if let BTerm::Pid(pid) = rhs.as_ref() { let (p, c) = extract_lam_pipeline(lhs)?; if p.is_none() || p == Some(*pid) { return Some((Some(*pid), c + 1u32)); } }
            if !uses_var(lhs, 0) { if let Some((pid, k)) = extract_stepper(&lhs.shift(-1, 0)) { let (p, c) = extract_lam_pipeline(rhs)?; if p.is_none() || p == Some(pid) { return Some((Some(pid), c + k)); } } }
            None
        }
        _ => None,
    }
}
pub(crate) fn extract_stepper(term: &BTerm) -> Option<(usize, BigUint)> {
    match term {
        BTerm::App(f, g) => if let BTerm::Nat(k) = f.as_ref() { extract_stepper(g).map(|(p, m)| (p, k * m)) } else { None },
        BTerm::Lam(b) => extract_lam_pipeline(b).and_then(|(p, s)| (!s.is_zero()).then_some((p?, s))),
        _ => None,
    }
}
pub(crate) fn extract_proj(term: &BTerm) -> Option<(usize, usize)> {
    let (mut w, mut cur) = (0usize, term); while let BTerm::Lam(b) = cur { w += 1; cur = b; }
    match *cur { BTerm::Var(db) if w > 0 && (db as usize) < w => Some((w, w - 1 - db as usize)), _ => None }
}
fn inline_locals(t: &BTerm, lam_d: u32, ctx: usize, arity: usize, env: &[EnvVal]) -> BTerm {
    match t {
        BTerm::Var(db) if *db >= lam_d && ((*db - lam_d) as usize) < ctx => {
            let slot = ctx - 1 - (*db - lam_d) as usize;
            if slot >= arity { if let Some(EnvVal::Term(lt, lc)) = env.get(slot - arity) { return lt.shift((lam_d as usize + ctx - *lc) as i32, 0); } }
            t.clone()
        }
        BTerm::Lam(b) => BTerm::lam(inline_locals(b, lam_d + 1, ctx, arity, env)),
        BTerm::App(l, r) => BTerm::app(inline_locals(l, lam_d, ctx, arity, env), inline_locals(r, lam_d, ctx, arity, env)),
        _ => t.clone(),
    }
}
fn beta_step(t: &BTerm, unroll: bool) -> Option<BTerm> {
    if is_y(t) { return None; }
    match t {
        BTerm::Lam(b) => beta_step(b, unroll).map(BTerm::lam),
        BTerm::App(f, x) => match f.as_ref() {
            _ if is_y(f) => None,
            BTerm::Lam(b) => Some(b.subst(0, x)),
            BTerm::Nat(n) if n.is_zero() => Some(BTerm::identity()),
            BTerm::Nat(n) => match x.as_ref() {
                BTerm::App(op2, g) if unroll && matches!(op2.as_ref(), BTerm::Nat(_)) => { let BTerm::Nat(m) = op2.as_ref() else { unreachable!() }; Some(BTerm::app(BTerm::Nat(n * m), (**g).clone())) }
                BTerm::Nat(m) if m.is_zero() || m.is_one() || n.is_one() => Some(BTerm::Nat(m.clone())),
                BTerm::Nat(m) => n.to_u32().filter(|&e| m.bits().saturating_mul(u64::from(e)) <= 1024).map(|e| BTerm::Nat(m.pow(e))),
                _ => {
                    if let Some(x2) = beta_step(x, unroll) { return Some(BTerm::app((**f).clone(), x2)); }
                    if !unroll || extract_stepper(x).is_some() { return None; }
                    let (n64, x_sh) = (n.to_u64().filter(|&v| v <= 64)?, x.shift(1, 0));
                    Some(BTerm::lam((0..n64).fold(BTerm::Var(0), |a, _| BTerm::app(x_sh.clone(), a))))
                }
            },
            _ => beta_step(f, unroll).map(|f2| BTerm::app(f2, (**x).clone())).or_else(|| beta_step(x, unroll).map(|x2| BTerm::app((**f).clone(), x2))),
        },
        _ => None,
    }
}
pub(crate) fn beta_reduce_mode(mut t: BTerm, unroll: bool) -> BTerm {
    for _ in 0..MAX_BETA_STEPS { if t.size_and_depth().0 > MAX_BETA_NODES { break; } match beta_step(&t, unroll) { Some(n) => t = n, None => break } } t
}

// --- First-order DAG builder (CSE + Func multi-output sharing) & TIPL lowering ---
type DagId = usize;
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum DagNode { Param(usize), Nat(BigUint), PidCall { pid: usize, args: Vec<DagId> }, StepLoop { pid: usize, timer: DagId, mult: BigUint, init: Vec<DagId> }, Proj { src: DagId, out: usize } }
#[derive(Default)]
struct Dag { nodes: Vec<DagNode>, intern: HashMap<DagNode, DagId> }
impl Dag {
    fn intern(&mut self, n: DagNode) -> DagId { if let Some(&id) = self.intern.get(&n) { return id; } let id = self.nodes.len(); self.nodes.push(n.clone()); self.intern.insert(n, id); id }
}
#[derive(Clone)]
enum EnvVal { Scalar(DagId), Tuple(DagId, usize), LitTuple(Vec<DagId>), Term(BTerm, usize) }
struct LowerCtx<'a> { dag: &'a mut Dag, env: &'a [EnvVal], irs: &'a [Arc<RegionIr>], arity: usize, ctx: usize }
impl LowerCtx<'_> {
    fn scalar(&mut self, t: &BTerm) -> Option<DagId> { match self.value(t)? { EnvVal::Scalar(id) => Some(id), _ => None } }
    fn step(&mut self, f: &BTerm, state: &BTerm) -> Option<EnvVal> {
        let (pid, timer, mult) = match f {
            BTerm::App(c, s) => if let Some((p, m)) = extract_stepper(s) { (p, self.scalar(c)?, m) }
                else if let (BTerm::Nat(n), BTerm::App(c2, s2)) = (c.as_ref(), s.as_ref()) { let (p, m) = extract_stepper(s2)?; (p, self.scalar(c2)?, n * m) } else { return None },
            BTerm::Lam(_) => { let (p, m) = extract_stepper(f)?; (p, self.dag.intern(DagNode::Nat(m)), BigUint::one()) }
            _ => return None,
        };
        let w = self.irs.get(pid)?.width;
        let init = match self.value(state)? {
            EnvVal::LitTuple(els) if els.len() == w => els,
            EnvVal::Tuple(src, tw) if tw == w => (0..w).map(|o| self.dag.intern(DagNode::Proj { src, out: o })).collect(),
            _ => return None,
        };
        Some(EnvVal::Tuple(self.dag.intern(DagNode::StepLoop { pid, timer, mult, init }), w))
    }
    fn value(&mut self, term: &BTerm) -> Option<EnvVal> {
        match term {
            BTerm::Var(db) if (*db as usize) < self.ctx => {
                let slot = self.ctx - 1 - *db as usize;
                if slot < self.arity { Some(EnvVal::Scalar(self.dag.intern(DagNode::Param(slot)))) }
                else { match self.env.get(slot - self.arity)? { EnvVal::Term(_, _) => None, v => Some(v.clone()) } }
            }
            BTerm::Nat(c) => Some(EnvVal::Scalar(self.dag.intern(DagNode::Nat(c.clone())))),
            BTerm::Lam(b) => {
                let (head, args) = collect_spine(b);
                if !matches!(head, BTerm::Var(0)) || args.iter().any(|a| uses_var(a, 0)) { return None; }
                Some(EnvVal::LitTuple(args.into_iter().map(|a| self.scalar(&a.shift(-1, 0))).collect::<Option<_>>()?))
            }
            BTerm::App(f, x) => {
                if let Some((pw, out)) = extract_proj(x) {
                    return match self.value(f)? { EnvVal::Tuple(src, w) if w == pw => Some(EnvVal::Scalar(self.dag.intern(DagNode::Proj { src, out }))), EnvVal::LitTuple(els) if els.len() == pw => Some(EnvVal::Scalar(els[out])), _ => None };
                }
                if let Some(s) = self.step(f, x) { return Some(s); }
                let (head, args) = collect_spine(term);
                if let BTerm::Pid(pid) = *head {
                    let w = self.irs.get(pid)?.width;
                    if args.len() == w { let a = args.into_iter().map(|a| self.scalar(a)).collect::<Option<_>>()?; return Some(EnvVal::Tuple(self.dag.intern(DagNode::PidCall { pid, args: a }), w)); }
                }
                None
            }
            _ => None,
        }
    }
}

fn try_single_pid(dag: &Dag, root_outs: &[DagId], irs: &[Arc<RegionIr>]) -> Option<FastBlindPlan> {
    let DagNode::Proj { src, .. } = dag.nodes[*root_outs.first()?] else { return None };
    let outputs: Vec<usize> = root_outs.iter().map(|&id| match dag.nodes[id] { DagNode::Proj { src: s, out } if s == src => Some(out), _ => None }).collect::<Option<_>>()?;
    let DagNode::StepLoop { pid, timer, mult, init } = &dag.nodes[src] else { return None };
    let steps = match &dag.nodes[*timer] {
        DagNode::Nat(n) => { let t = n * mult; if t.is_one() { StepSpec::One } else { StepSpec::Literal(t) } }
        DagNode::Param(p) => if mult.is_one() { StepSpec::Param(*p) } else { StepSpec::MultParam { param: *p, mult: mult.clone() } },
        _ => return None,
    };
    let (ir, mut params, mut consts) = (Arc::clone(&irs[*pid]), vec![None; irs[*pid].width], Vec::new());
    for (reg, &a) in init.iter().enumerate() {
        match &dag.nodes[a] { DagNode::Param(p) => params[reg] = Some(*p), DagNode::Nat(c) => if !c.is_zero() { consts.push((reg, Nat::from_biguint(c.clone()))); }, _ => return None }
    }
    Some(FastBlindPlan::SinglePid { ir, params, consts, steps, stop_var: None, outputs })
}
pub(crate) fn canonicalize_nodes(nodes: &[BNode]) -> (Vec<BNode>, HashMap<u32, u32>) {
    fn collect(nodes: &[BNode], map: &mut HashMap<u32, u32>, next: &mut u32) {
        for n in nodes {
            for v in row_vars(match n { BNode::Ordinary(r) => r, BNode::Call { header, .. } => header }) { map.entry(v).or_insert_with(|| { let i = *next; *next += 1; i }); }
            if let BNode::Call { body, .. } = n { collect(body, map, next); }
        }
    }
    let (mut map, mut next) = (HashMap::new(), 0u32);
    collect(nodes, &mut map, &mut next);
    (map_nodes(nodes, &|v| map[&v]), map)
}
struct EmitCtx<'a> { dag: &'a Dag, uses: Vec<usize>, cur: Vec<Option<u32>>, nr: u32, em: Vec<BNode>, ic: Vec<(u32, Nat)> }
impl EmitCtx<'_> {
    fn take(&mut self, id: DagId) -> u32 {
        self.uses[id] -= 1;
        if let DagNode::Nat(c) = &self.dag.nodes[id] { let r = self.nr; self.nr += 1; if !c.is_zero() { self.ic.push((r, Nat::from_biguint(c.clone()))); } return r; }
        let v = self.cur[id].expect("scalar DAG register assigned");
        if self.uses[id] == 0 { v } else {
            let (cp, kp) = (self.nr, self.nr + 1); self.nr += 2;
            self.em.push(BNode::Ordinary(Row::new(vec![v], vec![], vec![cp, kp]))); self.cur[id] = Some(kp); cp
        }
    }
}
fn compile_dag_to_plan(dag: &Dag, root_outs: &[DagId], irs: &[Arc<RegionIr>]) -> Option<FastBlindPlan> {
    if root_outs.is_empty() { return None; }
    if let Some(single) = try_single_pid(dag, root_outs, irs) { return Some(single); }
    let (n, mut reach, mut stack, mut uses) = (dag.nodes.len(), vec![false; dag.nodes.len()], root_outs.to_vec(), vec![0usize; dag.nodes.len()]);
    while let Some(id) = stack.pop() {
        if reach[id] { continue; }
        reach[id] = true;
        match &dag.nodes[id] {
            DagNode::PidCall { args, .. } => for &a in args { uses[a] += 1; stack.push(a); },
            DagNode::StepLoop { timer, init, .. } => { uses[*timer] += 1; stack.push(*timer); for &a in init { uses[a] += 1; stack.push(a); } }
            DagNode::Proj { src, .. } => stack.push(*src),
            _ => {}
        }
    }
    for &o in root_outs { uses[o] += 1; }
    let mut ec = EmitCtx { dag, uses, cur: vec![None; n], nr: 0, em: Vec::new(), ic: Vec::new() };
    let (mut init_params, mut tuple_regs) = (Vec::new(), vec![Vec::new(); n]);
    for id in 0..n {
        if !reach[id] { continue; }
        match &dag.nodes[id] {
            DagNode::Param(p) => { init_params.push((ec.nr, *p)); ec.cur[id] = Some(ec.nr); ec.nr += 1; }
            DagNode::Nat(_) => {}
            DagNode::PidCall { pid, args } => { let regs: Vec<u32> = args.iter().map(|&a| ec.take(a)).collect(); ec.em.extend(region_to_nodes(&irs[*pid], &|lv| regs[lv as usize])); tuple_regs[id] = regs; }
            DagNode::StepLoop { pid, timer, mult, init } => {
                let (t, regs) = (ec.take(*timer), init.iter().map(|&a| ec.take(a)).collect::<Vec<_>>());
                let body = region_to_nodes(&irs[*pid], &|lv| regs[lv as usize]);
                let call_node = if mult.is_one() { BNode::Call { header: Row::new(vec![t], vec![], vec![]), body } } else {
                    let (m, mr, mb) = (ec.nr, ec.nr + 1, ec.nr + 2); ec.nr += 3; ec.ic.push((m, Nat::from_biguint(mult.clone())));
                    BNode::Call { header: Row::new(vec![t], vec![], vec![]), body: vec![BNode::Ordinary(Row::new(vec![m], vec![], vec![mr, mb])), BNode::Ordinary(Row::new(vec![mb], vec![], vec![m])), BNode::Call { header: Row::new(vec![mr], vec![], vec![]), body }] }
                };
                ec.em.push(call_node); tuple_regs[id] = regs;
            }
            DagNode::Proj { src, out } => ec.cur[id] = Some(tuple_regs[*src][*out]),
        }
    }
    let mut out_regs: Vec<u32> = root_outs.iter().map(|&o| ec.take(o)).collect();
    optimize_fused_nodes(&mut ec.em, &mut out_regs, &init_params.iter().map(|&(r, _)| r).chain(ec.ic.iter().map(|&(r, _)| r)).collect());
    for &o in &out_regs { if !mentions_var(&ec.em, o) { ec.em.push(BNode::Ordinary(Row::new(vec![o, ec.nr], vec![], vec![]))); ec.nr += 1; } }
    let (nodes, var_map) = canonicalize_nodes(&ec.em);
    let ir = lower_tree(&nodes).ok()?;
    let (mut params, mut consts) = (vec![None; ir.width], Vec::new());
    for (r, p) in init_params { if let Some(&cr) = var_map.get(&r) { params[cr as usize] = Some(p); } }
    for (r, val) in ec.ic { if let Some(&cr) = var_map.get(&r) { consts.push((cr as usize, val)); } }
    Some(FastBlindPlan::Fused { ir, nodes, params, consts, steps: StepSpec::One, stop_var: None, outputs: out_regs.iter().map(|r| var_map.get(r).map(|&c| c as usize)).collect::<Option<_>>()? })
}

/// Recognize and fuse a first-order bridged [`Expr`] (`arity` formal parameters) into a [`FastBlindPlan`].
#[must_use]
pub fn try_fuse_expr_to_plan(expr: &Expr, num_pids: usize, arity: u64, pid_irs: &[Arc<RegionIr>]) -> Option<FastBlindPlan> { try_fuse_func_to_plan(&Func { arity, assigns: Vec::new(), returns: vec![expr.clone()] }, num_pids, pid_irs) }

/// Recognize and fuse a first-order bridged [`Func`] (preserving shared multi-output `assigns`) into a [`FastBlindPlan`].
#[must_use]
pub fn try_fuse_func_to_plan(func: &Func, num_pids: usize, pid_irs: &[Arc<RegionIr>]) -> Option<FastBlindPlan> {
    if func.returns.is_empty() || num_pids > pid_irs.len() { return None; }
    if let Some(plan) = crate::loop_fuse::try_fuse_loop_func(func, num_pids, pid_irs) { return Some(plan); }
    let (arity, mut dag, mut env) = (usize::try_from(func.arity).ok()?, Dag::default(), Vec::with_capacity(func.assigns.len()));
    for (i, assign) in func.assigns.iter().enumerate() {
        let ctx = arity.checked_add(i)?;
        let reduced = beta_reduce_mode(inline_locals(&BTerm::from_expr_with_ctx(assign, num_pids, ctx as u64).ok()?, 0, ctx, arity, &env), true);
        env.push((LowerCtx { dag: &mut dag, env: &env, irs: pid_irs, arity, ctx }).value(&reduced).unwrap_or(EnvVal::Term(reduced, ctx)));
    }
    let (ret_ctx, mut root_outs) = (arity.checked_add(func.assigns.len())?, Vec::with_capacity(func.returns.len()));
    for ret in &func.returns {
        let reduced = beta_reduce_mode(inline_locals(&BTerm::from_expr_with_ctx(ret, num_pids, ret_ctx as u64).ok()?, 0, ret_ctx, arity, &env), true);
        match (LowerCtx { dag: &mut dag, env: &env, irs: pid_irs, arity, ctx: ret_ctx }).value(&reduced)? {
            EnvVal::Scalar(id) => root_outs.push(id),
            EnvVal::LitTuple(els) if func.returns.len() == 1 => root_outs.extend(els),
            EnvVal::Tuple(src, w) if func.returns.len() == 1 => root_outs.extend((0..w).map(|o| dag.intern(DagNode::Proj { src, out: o }))),
            _ => return None,
        }
    }
    compile_dag_to_plan(&dag, &root_outs, pid_irs)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::blind_bridge::bterm_to_expr;
    use blind_codec::decode;
    use blind_core::PoolConfig;
    fn ord(s: &[u32], g: &[u32], t: &[u32]) -> BNode { BNode::Ordinary(Row::new(s, g, t)) }
    fn call(t: u32, g: &[u32], body: Vec<BNode>) -> BNode { BNode::Call { header: Row::new(&[t][..], g, &[][..]), body } }
    fn big(n: u64) -> BigUint { BigUint::from(n) }
    fn nat(n: u64) -> BTerm { BTerm::Nat(big(n)) }
    fn open(t: BTerm, p: usize, ctx: usize) -> Expr { let mut e = bterm_to_expr(&(0..ctx).fold(t, |a, _| BTerm::lam(a)), p).unwrap(); e.nodes[0].k -= ctx as u64; e }
    fn proj(w: usize, o: usize) -> BTerm { (0..w).fold(BTerm::Var((w - 1 - o) as u32), |t, _| BTerm::lam(t)) }
    fn cpid(p: usize, args: Vec<BTerm>) -> BTerm { args.into_iter().fold(BTerm::Pid(p), BTerm::app) }
    fn add_t(p: usize, x: BTerm, y: BTerm) -> BTerm { BTerm::app(cpid(p, vec![x, nat(0), y]), proj(3, 1)) }
    fn mul_t(p: usize, x: BTerm, y: BTerm) -> BTerm { BTerm::app(cpid(p, vec![x, y, nat(0), nat(0)]), proj(4, 2)) }
    fn divmod_raw(p: usize, n: BTerm, d: BTerm) -> BTerm { cpid(p, vec![n, nat(0), nat(0), nat(1), d, nat(0), nat(1), nat(0), nat(0), nat(0), nat(0), nat(0)]) }
    fn irs_std() -> Vec<Arc<RegionIr>> {
        vec![lower_tree(&[ord(&[0], &[], &[1]), ord(&[2], &[], &[1])]).unwrap(), lower_tree(&[call(0, &[], vec![ord(&[1], &[], &[2, 3]), ord(&[3], &[], &[1])])]).unwrap(),
             lower_tree(&[ord(&[0], &[], &[1, 2]), call(2, &[3], vec![ord(&[1, 4], &[], &[5]), ord(&[6], &[], &[7, 8]), ord(&[8], &[], &[6]), ord(&[7], &[4], &[9]), ord(&[5], &[4], &[1, 10]), ord(&[5], &[], &[4]), ord(&[10], &[], &[4]), ord(&[3], &[], &[9]), ord(&[7], &[], &[3, 11])])]).unwrap(),
             lower_tree(&[ord(&[0], &[], &[1, 2])]).unwrap(), lower_tree(&[ord(&[0], &[], &[1]), ord(&[2], &[], &[0, 1]), ord(&[1], &[], &[2])]).unwrap()]
    }
    #[test] fn poly_twice_and_pid_roundtrip() {
        let (irs, mut pool, mut stats) = (irs_std(), Pool::new(PoolConfig::default()), BlindStats::default());
        let plan = try_fuse_expr_to_plan(&open(add_t(0, mul_t(1, BTerm::Var(1), BTerm::Var(1)), BTerm::Var(0)), 5, 2), 5, 2, &irs).unwrap();
        assert_eq!((eval_fast_plan(&plan, &[big(7), big(5)], &mut pool, &mut stats).unwrap(), stats.blind_calls), (vec![big(54)], 1));
        let FastBlindPlan::Fused { ir, .. } = &plan else { panic!("expected Fused") };
        assert_eq!(lower_tree(&decode(&Nat::from_biguint(compile_plan_to_pid(&plan).unwrap()), &Limits::default(), None).unwrap()).unwrap().ir_hash, ir.ir_hash);
        let twice = BTerm::lam(BTerm::lam(BTerm::app(BTerm::Var(1), BTerm::app(BTerm::Var(1), BTerm::Var(0)))));
        let tplan = try_fuse_expr_to_plan(&open(BTerm::app(BTerm::app(twice, BTerm::lam(add_t(0, BTerm::Var(0), nat(1)))), nat(40)), 5, 0), 5, 0, &irs).unwrap();
        let mut s2 = BlindStats::default();
        assert_eq!((eval_fast_plan(&tplan, &[], &mut pool, &mut s2).unwrap(), s2.blind_calls), (vec![big(42)], 1));
    }
    #[test] fn quot_rem_plus_one_and_dead_output_pruning() {
        let (irs, mut pool, mut stats) = (irs_std(), Pool::new(PoolConfig::default()), BlindStats::default());
        let func = Func { arity: 2, assigns: vec![open(divmod_raw(2, BTerm::Var(1), BTerm::Var(0)), 5, 2), open(BTerm::app(BTerm::Var(0), proj(12, 11)), 5, 3), open(BTerm::app(BTerm::Var(1), proj(12, 1)), 5, 4), open(add_t(0, BTerm::Var(1), nat(1)), 5, 5)], returns: vec![open(BTerm::Var(0), 5, 6), open(BTerm::Var(1), 5, 6)] };
        let plan = try_fuse_func_to_plan(&func, 5, &irs).unwrap();
        assert!(matches!(&plan, FastBlindPlan::Fused { nodes, .. } if nodes.iter().filter(|n| matches!(n, BNode::Call { .. })).count() == 1));
        assert_eq!((eval_fast_plan(&plan, &[big(43), big(5)], &mut pool, &mut stats).unwrap(), stats.blind_calls), (vec![big(9), big(3)], 1));
        let rem_plan = try_fuse_expr_to_plan(&open(BTerm::app(divmod_raw(2, nat(100), nat(7)), proj(12, 1)), 5, 0), 5, 0, &irs).unwrap();
        assert!(matches!(&rem_plan, FastBlindPlan::Fused { ir, .. } if ir.width < irs[2].width));
        let mut s2 = BlindStats::default();
        assert_eq!((eval_fast_plan(&rem_plan, &[], &mut pool, &mut s2).unwrap(), s2.blind_calls), (vec![big(2)], 1));
        let dup_plan = try_fuse_expr_to_plan(&open(BTerm::app(cpid(3, vec![nat(7), nat(0), nat(0)]), proj(3, 2)), 5, 0), 5, 0, &irs).unwrap();
        assert!(matches!(&dup_plan, FastBlindPlan::Fused { ir, .. } if ir.width == 2));
        assert_eq!(eval_fast_plan(&dup_plan, &[], &mut pool, &mut s2).unwrap(), vec![big(7)]);
    }
    #[test] fn fib_stepper_single_pid_nested_and_zero_shortcut() {
        let (irs, mut pool, mut stats) = (irs_std(), Pool::new(PoolConfig::default()), BlindStats::default());
        let (stepper, tup) = (BTerm::lam(BTerm::app(BTerm::Var(0), BTerm::Pid(4))), BTerm::lam(BTerm::app(BTerm::app(BTerm::app(BTerm::Var(0), nat(0)), nat(0)), nat(1))));
        let loop10 = BTerm::app(BTerm::app(nat(10), stepper.clone()), tup.clone());
        let plan = try_fuse_expr_to_plan(&open(loop10.clone(), 5, 0), 5, 0, &irs).unwrap();
        assert!(matches!(plan, FastBlindPlan::SinglePid { steps: StepSpec::Literal(ref n), .. } if *n == big(10)));
        assert_eq!((eval_fast_plan(&plan, &[], &mut pool, &mut stats).unwrap(), stats.blind_calls, stats.blind_tn_calls), (vec![big(55), big(0), big(89)], 1, 1));
        let mut s2 = BlindStats::default();
        let nplan = try_fuse_expr_to_plan(&open(add_t(0, BTerm::app(loop10, proj(3, 0)), nat(1)), 5, 0), 5, 0, &irs).unwrap();
        assert_eq!((eval_fast_plan(&nplan, &[], &mut pool, &mut s2).unwrap(), s2.blind_calls), (vec![big(56)], 1));
        let dplan = try_fuse_expr_to_plan(&open(BTerm::app(BTerm::app(BTerm::Var(0), stepper.clone()), tup), 5, 1), 5, 1, &irs).unwrap();
        assert!(matches!(dplan, FastBlindPlan::SinglePid { steps: StepSpec::Param(0), .. }));
        assert_eq!(eval_fast_plan(&dplan, &[big(0)], &mut pool, &mut s2).unwrap(), vec![big(0), big(0), big(1)]);
        assert_eq!(eval_fast_plan(&dplan, &[big(10)], &mut pool, &mut s2).unwrap(), vec![big(55), big(0), big(89)]);
        let ztup = BTerm::lam(BTerm::app(BTerm::app(BTerm::app(BTerm::Var(0), nat(0)), nat(0)), nat(0)));
        let zplan = try_fuse_expr_to_plan(&open(BTerm::app(BTerm::app(nat(1_000_000), stepper), ztup), 5, 0), 5, 0, &irs).unwrap();
        let mut s3 = BlindStats::default();
        assert_eq!((eval_fast_plan(&zplan, &[], &mut pool, &mut s3).unwrap(), s3.zero_shortcuts, s3.blind_calls), (vec![big(0), big(0), big(0)], 1, 0));
    }
}
