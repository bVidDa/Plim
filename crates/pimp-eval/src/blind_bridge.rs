//! Live `Blind::Pool` CPS execution & `T = n` / `for..while` / `while` acceleration bridge.
//! Imported `PID`s (`0..p-1`) use explicit [`BTerm::Pid`] nodes (capture-free). Zero floats (`0`). `wasm32`-clean.

use crate::eval::{expr_within_budget, EvalBudget, EvalStatus};
use blind_bigint::Nat;
use blind_codec::Limits;
use blind_core::{Pool, PoolConfig, StopResult};
use blind_ir::RegionIr;
use num_bigint::BigUint;
use num_traits::{One, ToPrimitive, Zero};
use pimp_codec::{BridgedExpr, BridgedFunc, Expr, Node, NodeKind};
use std::sync::Arc;

const DEFAULT_BRIDGE_MAX_VALUE_BITS: u64 = 1 << 26;
const UNBOUNDED_WHILE_HORIZON: u64 = 1u64 << 60;

/// Execution telemetry collected across `Blind::Pool` bridge calls.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct BlindStats { pub blind_calls: u64, pub blind_t1_calls: u64, pub blind_tn_calls: u64, pub total_logical_steps: BigUint, pub zero_shortcuts: u64 }

fn default_pool_config() -> PoolConfig { let mut c = PoolConfig::default(); c.bit_budget.max_value_bits = Some(DEFAULT_BRIDGE_MAX_VALUE_BITS); c }

/// Construct a persistent `Blind::Pool` configured with the bridge's `2^26`-bit value budget.
#[must_use] pub fn default_pool() -> Pool { Pool::new(default_pool_config()) }

struct RunCtx<'a> { pool: &'a mut Pool, irs: &'a [Arc<RegionIr>], stats: &'a mut BlindStats }
impl RunCtx<'_> {
    fn prep(&self, pid: usize, init: &[BigUint], stop: Option<usize>) -> Result<Arc<RegionIr>, String> {
        let ir = self.irs.get(pid).ok_or_else(|| format!("PID index {pid} out of range"))?;
        if init.len() != ir.width { return Err(format!("PID #{pid} expects {} inputs, got {}", ir.width, init.len())); }
        if stop.is_some_and(|g| g >= ir.width) { return Err(format!("stop var out of range for width {}", ir.width)); }
        Ok(Arc::clone(ir))
    }
    fn step_n_with_stop(&mut self, pid: usize, init: &[BigUint], steps: &BigUint, stop: Option<usize>) -> Result<Vec<BigUint>, String> {
        let ir = self.prep(pid, init, stop)?;
        if steps.is_zero() { return Ok(init.to_vec()); }
        if stop.is_none() && init.iter().all(Zero::is_zero) {
            self.stats.zero_shortcuts += 1; self.stats.total_logical_steps += steps;
            return Ok(vec![BigUint::zero(); ir.width]);
        }
        let init_nat: Vec<Nat> = init.iter().map(|v| Nat::from_biguint(v.clone())).collect();
        let res = self.pool.evaluate(&ir, &init_nat, &Nat::from_biguint(steps.clone()), stop).map_err(|e| format!("blind evaluate PID #{pid}: {e}"))?;
        self.stats.blind_calls += 1;
        if steps.is_one() && stop.is_none() { self.stats.blind_t1_calls += 1; } else { self.stats.blind_tn_calls += 1; }
        self.stats.total_logical_steps += res.steps.to_biguint();
        Ok(res.values.iter().map(Nat::to_biguint).collect())
    }
    fn first_zero_until(&mut self, pid: usize, init: &[BigUint], horizon: &BigUint, stop: usize) -> Result<StopResult, String> {
        let ir = self.prep(pid, init, Some(stop))?;
        if init[stop].is_zero() { return Ok(StopResult::Found(Nat::ZERO)); }
        let init_nat: Vec<Nat> = init.iter().map(|v| Nat::from_biguint(v.clone())).collect();
        self.pool.first_zero_until(&ir, &init_nat, &Nat::from_biguint(horizon.clone()), stop).map_err(|e| format!("blind first_zero_until PID #{pid}: {e}"))
    }
}

macro_rules! impl_rt_api { () => {
    #[must_use] pub fn len(&self) -> usize { self.irs.len() }
    #[must_use] pub fn is_empty(&self) -> bool { self.irs.is_empty() }
    #[must_use] pub fn pids(&self) -> &[BigUint] { &self.pids }
    #[must_use] pub fn width(&self, pid_idx: usize) -> usize { self.irs[pid_idx].width }
    pub fn step_n(&mut self, pid_idx: usize, initial: &[BigUint], steps: &BigUint) -> Result<Vec<BigUint>, String> { self.step_n_with_stop(pid_idx, initial, steps, None) }
    pub fn step_n_with_stop(&mut self, pid_idx: usize, initial: &[BigUint], steps: &BigUint, stop_var: Option<usize>) -> Result<Vec<BigUint>, String> { self.ctx().step_n_with_stop(pid_idx, initial, steps, stop_var) }
    pub fn first_zero_until(&mut self, pid_idx: usize, initial: &[BigUint], horizon: &BigUint, stop_var: usize) -> Result<StopResult, String> { self.ctx().first_zero_until(pid_idx, initial, horizon, stop_var) }
}; }

/// Owned `Blind::Pool` runtime holding analyzed `RegionIr`s for a `PEID`/`PFID` `PID` table.
pub struct BlindRuntime { pool: Pool, pids: Vec<BigUint>, irs: Vec<Arc<RegionIr>>, pub stats: BlindStats }
impl BlindRuntime {
    pub fn new(pids: &[BigUint]) -> Result<Self, String> { Self::with_config(pids, default_pool_config()) }
    pub fn with_config(pids: &[BigUint], config: PoolConfig) -> Result<Self, String> {
        let (mut pool, limits, mut irs) = (Pool::new(config), Limits::default(), Vec::with_capacity(pids.len()));
        for p in pids { irs.push(pool.analyze(&Nat::from_biguint(p.clone()), &limits, None).map_err(|e| format!("blind analyze PID {p}: {e}"))?); }
        Ok(Self { pool, pids: pids.to_vec(), irs, stats: BlindStats::default() })
    }
    #[must_use] pub fn from_irs(pids: Vec<BigUint>, irs: Vec<Arc<RegionIr>>) -> Self {
        let mut pool = default_pool();
        for ir in &irs { pool.intern_ir(Arc::clone(ir)); }
        Self { pool, pids, irs, stats: BlindStats::default() }
    }
    #[must_use] pub fn pool(&self) -> &Pool { &self.pool }
    pub fn pool_mut(&mut self) -> &mut Pool { &mut self.pool }
    fn ctx(&mut self) -> RunCtx<'_> { RunCtx { pool: &mut self.pool, irs: &self.irs, stats: &mut self.stats } }
    impl_rt_api!();
}

/// Persistent-`Pool` borrowed runtime (zero `Pool::new` allocation across evaluations).
pub struct BorrowedBlindRuntime<'a> { pub pool: &'a mut Pool, pids: &'a [BigUint], irs: &'a [Arc<RegionIr>], pub stats: BlindStats }
impl<'a> BorrowedBlindRuntime<'a> {
    pub fn new(pool: &'a mut Pool, pids: &'a [BigUint], irs: &'a [Arc<RegionIr>]) -> Self {
        for ir in irs { pool.intern_ir(Arc::clone(ir)); }
        Self { pool, pids, irs, stats: BlindStats::default() }
    }
    fn ctx(&mut self) -> RunCtx<'_> { RunCtx { pool: self.pool, irs: self.irs, stats: &mut self.stats } }
    impl_rt_api!();
}

/// Bridged De Bruijn lambda + native Church `Nat` + capture-free `Pid(i)` AST.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum BTerm { Var(u32), Lam(Box<BTerm>), App(Box<BTerm>, Box<BTerm>), Nat(BigUint), Pid(usize), AddK(BigUint), Acc(BigUint) }
impl BTerm {
    #[must_use] pub fn identity() -> Self { Self::lam(Self::Var(0)) }
    #[must_use] pub fn lam(b: Self) -> Self { Self::Lam(Box::new(b)) }
    #[must_use] pub fn app(l: Self, r: Self) -> Self { Self::App(Box::new(l), Box::new(r)) }
    pub fn from_expr(expr: &Expr, num_pids: usize) -> Result<Self, String> { Self::from_expr_with_ctx(expr, num_pids, 0) }
    pub fn from_expr_with_ctx(expr: &Expr, num_pids: usize, extra_ctx: u64) -> Result<Self, String> {
        let p = u64::try_from(num_pids).map_err(|_| "PID table too large".to_string())?;
        let base_d = p.checked_add(extra_ctx).ok_or_else(|| "context depth overflow".to_string())?;
        fn go(expr: &Expr, idx: usize, d: u64, p: u64) -> Result<(BTerm, usize), String> {
            let node = expr.nodes.get(idx).ok_or_else(|| "truncated Expr node".to_string())?;
            let d_in = d.checked_add(node.k).ok_or_else(|| "lambda depth overflow".to_string())?;
            let (mut t, nxt) = match &node.kind {
                NodeKind::Var(v) if *v < p => (BTerm::Pid(*v as usize), idx + 1),
                NodeKind::Var(v) => (BTerm::Var(d_in.checked_sub(1).and_then(|t| t.checked_sub(*v)).and_then(|x| u32::try_from(x).ok())
                    .ok_or_else(|| format!("invalid De Bruijn level {v} at depth {d_in}"))?), idx + 1),
                NodeKind::Nat(c) => (BTerm::Nat(c.clone()), idx + 1),
                NodeKind::App { .. } => { let (lt, ri) = go(expr, idx + 1, d_in, p)?; let (rt, nxt) = go(expr, ri, d_in, p)?; (BTerm::app(lt, rt), nxt) }
            };
            for _ in 0..node.k { t = BTerm::lam(t); }
            Ok((t, nxt))
        }
        Ok(go(expr, 0, base_d, p)?.0)
    }
    #[must_use] pub fn shift(&self, delta: i32, cutoff: u32) -> Self {
        if delta == 0 { return self.clone(); }
        match self {
            Self::Var(i) if *i >= cutoff => Self::Var((*i as i64 + i64::from(delta)) as u32),
            Self::Lam(b) => Self::lam(b.shift(delta, cutoff + 1)),
            Self::App(l, r) => Self::app(l.shift(delta, cutoff), r.shift(delta, cutoff)),
            _ => self.clone(),
        }
    }
    #[must_use] pub fn subst(&self, idx: u32, val: &BTerm) -> Self {
        match self {
            Self::Var(i) if *i == idx => val.clone(),
            Self::Var(i) if *i > idx => Self::Var(*i - 1),
            Self::Lam(b) => Self::lam(b.subst(idx + 1, &val.shift(1, 0))),
            Self::App(l, r) => Self::app(l.subst(idx, val), r.subst(idx, val)),
            _ => self.clone(),
        }
    }
    #[must_use] pub fn size_and_depth(&self) -> (usize, usize) {
        let (mut count, mut max_d, mut stack) = (0usize, 0usize, vec![(self, 1usize)]);
        while let Some((n, d)) = stack.pop() {
            (count, max_d) = (count + 1, max_d.max(d));
            if let Self::Lam(b) = n { stack.push((b, d + 1)); }
            else if let Self::App(l, r) = n { stack.push((r, d + 1)); stack.push((l, d + 1)); }
        }
        (count, max_d)
    }
}

/// Convert a [`BTerm`] back into a canonical preorder [`Expr`] at `context = num_pids`.
#[must_use]
pub fn bterm_to_expr(term: &BTerm, num_pids: usize) -> Option<Expr> {
    let p = u64::try_from(num_pids).ok()?;
    fn go(mut term: &BTerm, d: u64, p: u64, out: &mut Vec<Node>) -> Option<()> {
        let mut k = 0u64;
        while let BTerm::Lam(body) = term { k = k.checked_add(1)?; term = body; }
        let (d_in, lam_d) = (d.checked_add(k)?, d.checked_add(k)?.checked_sub(p)?);
        match term {
            BTerm::Var(i) if u64::from(*i) < lam_d => out.push(Node { k, kind: NodeKind::Var(d_in - 1 - u64::from(*i)) }),
            BTerm::Pid(i) if u64::try_from(*i).ok().is_some_and(|lv| lv < p) => out.push(Node { k, kind: NodeKind::Var(*i as u64) }),
            BTerm::Nat(c) => out.push(Node { k, kind: NodeKind::Nat(c.clone()) }),
            BTerm::App(l, r) => {
                let pos = out.len(); out.push(Node { k, kind: NodeKind::App { right: 0 } });
                go(l, d_in, p, out)?;
                let rp = out.len(); if let NodeKind::App { right } = &mut out[pos].kind { *right = rp; }
                return go(r, d_in, p, out);
            }
            _ => return None,
        }
        Some(())
    }
    let mut nodes = Vec::new(); go(term, p, p, &mut nodes)?; Some(Expr { nodes })
}

fn any_leaf(t: &BTerm, d: u32, p: &impl Fn(&BTerm, u32) -> bool) -> bool {
    match t { BTerm::Lam(b) => any_leaf(b, d + 1, p), BTerm::App(l, r) => any_leaf(l, d, p) || any_leaf(r, d, p), x => p(x, d) }
}
fn has_free_var_ge(t: &BTerm, d: u32) -> bool { any_leaf(t, d, &|x, d| matches!(x, BTerm::Var(v) if *v >= d)) }
fn uses_var(t: &BTerm, tgt: u32) -> bool { any_leaf(t, tgt, &|x, d| matches!(x, BTerm::Var(v) if *v == d)) }
fn contains_pid(t: &BTerm) -> bool { any_leaf(t, 0, &|x, _| matches!(x, BTerm::Pid(_))) }
fn is_const_or_id_lam(t: &BTerm) -> bool { matches!(t, BTerm::Lam(b) if matches!(b.as_ref(), BTerm::Var(0)) || !uses_var(b, 0)) }
fn is_y(t: &BTerm) -> bool {
    let half = |h: &BTerm| matches!(h, BTerm::Lam(b) if matches!(b.as_ref(), BTerm::App(f, xx)
        if matches!(f.as_ref(), BTerm::Var(1)) && matches!(xx.as_ref(), BTerm::App(a, c) if matches!((a.as_ref(), c.as_ref()), (BTerm::Var(0), BTerm::Var(0))))));
    matches!(t, BTerm::Lam(b) if matches!(b.as_ref(), BTerm::App(l, r) if half(l) && half(r)))
}
fn collect_spine(mut t: &BTerm) -> (&BTerm, Vec<&BTerm>) {
    let mut args = Vec::new(); while let BTerm::App(l, r) = t { args.push(r.as_ref()); t = l; } args.reverse(); (t, args)
}
fn make_church_tuple(vals: &[BigUint]) -> BTerm { BTerm::lam(vals.iter().fold(BTerm::Var(0), |a, v| BTerm::app(a, BTerm::Nat(v.clone())))) }

fn extract_lam_pipeline(term: &BTerm) -> Option<(Option<usize>, BigUint)> {
    match term {
        BTerm::Var(0) => Some((None, BigUint::zero())),
        BTerm::App(lhs, rhs) => {
            if let BTerm::Pid(pid) = rhs.as_ref() {
                let (p, cnt) = extract_lam_pipeline(lhs)?;
                if p.is_none() || p == Some(*pid) { return Some((Some(*pid), cnt + 1u32)); }
            }
            if !uses_var(lhs, 0) {
                if let Some((pid, k)) = extract_stepper(&lhs.shift(-1, 0)) {
                    let (p, cnt) = extract_lam_pipeline(rhs)?;
                    if p.is_none() || p == Some(pid) { return Some((Some(pid), cnt + k)); }
                }
            }
            None
        }
        _ => None,
    }
}
fn extract_stepper(term: &BTerm) -> Option<(usize, BigUint)> {
    match term {
        BTerm::App(f, g) => match f.as_ref() { BTerm::Nat(k) => extract_stepper(g).map(|(p, m)| (p, k * m)), _ => None },
        BTerm::Lam(b) => extract_lam_pipeline(b).and_then(|(p, s)| (!s.is_zero()).then_some((p?, s))),
        _ => None,
    }
}
fn extract_proj(mut t: &BTerm, width: usize) -> Option<usize> {
    let mut k = 0usize; while let BTerm::Lam(b) = t { k += 1; t = b; }
    match t { BTerm::Var(i) if k == width && (*i as usize) < width => Some(width - 1 - *i as usize), _ => None }
}
fn extract_guarded(body: &BTerm, rec: bool, rt: &RunCtx<'_>) -> Option<(usize, usize)> {
    let BTerm::App(ct, els) = body else { return None };
    let BTerm::App(cond, then_lam) = ct.as_ref() else { return None };
    let (BTerm::Lam(then_b), BTerm::App(sv, pi)) = (then_lam.as_ref(), cond.as_ref()) else { return None };
    if !matches!((els.as_ref(), sv.as_ref()), (BTerm::Var(0), BTerm::Var(0))) { return None; }
    let step_t = if rec {
        let BTerm::App(rv, ns) = then_b.as_ref() else { return None };
        if !matches!(rv.as_ref(), BTerm::Var(2)) { return None; }
        ns.as_ref()
    } else { then_b.as_ref() };
    let pid = match step_t {
        BTerm::App(l, r) => match (l.as_ref(), r.as_ref()) {
            (BTerm::Var(1), BTerm::Pid(p)) => *p,
            (BTerm::Lam(b), BTerm::Var(1)) => match b.as_ref() { BTerm::App(x, y) if matches!(x.as_ref(), BTerm::Var(0)) => match y.as_ref() { BTerm::Pid(p) => *p, _ => return None }, _ => return None },
            _ => return None,
        },
        _ => return None,
    };
    (pid < rt.irs.len()).then(|| extract_proj(pi, rt.irs[pid].width).map(|g| (pid, g))).flatten()
}

fn read_nats(args: &[&BTerm], rt: &mut RunCtx<'_>, budget: &EvalBudget, left: &mut usize) -> Result<Option<Vec<BigUint>>, String> {
    if args.iter().any(|a| has_free_var_ge(a, 0)) { return Ok(None); }
    let mut vals = Vec::with_capacity(args.len());
    for a in args { let Some(v) = bterm_as_nat_inner(a, rt, budget, left)? else { return Ok(None); }; vals.push(v); }
    Ok(Some(vals))
}
fn extract_tuple_vals(state: &BTerm, width: usize, rt: &mut RunCtx<'_>, budget: &EvalBudget, left: &mut usize) -> Result<Option<Vec<BigUint>>, String> {
    let BTerm::Lam(body) = state else { return Ok(None); };
    let (head, args) = collect_spine(body);
    if !matches!(head, BTerm::Var(0)) || args.len() != width { return Ok(None); }
    read_nats(&args, rt, budget, left)
}
fn dispatch_stepper(pid: usize, steps: &BigUint, stop: Option<usize>, state: &BTerm, rt: &mut RunCtx<'_>, budget: &EvalBudget, left: &mut usize) -> Result<Option<BTerm>, String> {
    if pid >= rt.irs.len() { return Err(format!("PID index {pid} out of range")); }
    let Some(vals) = extract_tuple_vals(state, rt.irs[pid].width, rt, budget, left)? else { return Ok(None); };
    Ok(Some(make_church_tuple(&rt.step_n_with_stop(pid, &vals, steps, stop)?)))
}

enum Step { Next(BTerm), Done(EvalStatus) }
impl Step { fn map(self, f: impl FnOnce(BTerm) -> BTerm) -> Self { match self { Self::Next(t) => Self::Next(f(t)), x => x } } }
fn step_or_pass(s: Step, wrap: impl FnOnce(BTerm) -> BTerm) -> Option<Step> {
    match s { Step::Next(t) => Some(Step::Next(wrap(t))), Step::Done(EvalStatus::NormalForm) => None, other => Some(other) }
}
fn step_iter_nat(n: &BigUint, step: &BTerm, state: &BTerm, rt: &mut RunCtx<'_>, budget: &EvalBudget, left: &mut usize) -> Result<Step, String> {
    let (mut cur, st) = normalize_bterm_inner(state.clone(), rt, budget, left)?;
    if st != EvalStatus::NormalForm { return Ok(Step::Done(st)); }
    for _ in 0..n.to_usize().unwrap_or(usize::MAX) {
        if *left == 0 { return Ok(Step::Done(EvalStatus::StepLimit)); }
        *left -= 1;
        let (next, st) = normalize_bterm_inner(BTerm::app(step.clone(), cur.clone()), rt, budget, left)?;
        if st != EvalStatus::NormalForm { return Ok(Step::Done(st)); }
        if next == cur { break; }
        cur = next;
    }
    Ok(Step::Next(cur))
}

fn step_bridged(term: &BTerm, rt: &mut RunCtx<'_>, budget: &EvalBudget, left: &mut usize) -> Result<Step, String> {
    let BTerm::App(f, x) = term else {
        return match term { BTerm::Lam(b) => Ok(step_bridged(b, rt, budget, left)?.map(BTerm::lam)), _ => Ok(Step::Done(EvalStatus::NormalForm)) };
    };
    if let BTerm::App(op, s_raw) = f.as_ref() {
        if let BTerm::Nat(n) = op.as_ref() {
            if n.is_zero() { return Ok(Step::Next(BTerm::app(BTerm::identity(), (**x).clone()))); }
            if is_const_or_id_lam(s_raw) { return Ok(Step::Next(BTerm::app((**s_raw).clone(), (**x).clone()))); }
            if let BTerm::App(op2, g) = s_raw.as_ref() {
                if let BTerm::Nat(m) = op2.as_ref() { return Ok(Step::Next(BTerm::app(BTerm::app(BTerm::Nat(n * m), (**g).clone()), (**x).clone()))); }
            }
            // Rules B1 (`T = n`) & B3 (`for (n) while (r_g)`).
            let blind_step = extract_stepper(s_raw).map(|(p, m)| (p, n * m, None))
                .or_else(|| match s_raw.as_ref() { BTerm::Lam(b) => extract_guarded(b, false, rt).map(|(p, g)| (p, n.clone(), Some(g))), _ => None });
            if let Some((pid, steps, stop)) = blind_step {
                if let Some(res) = dispatch_stepper(pid, &steps, stop, x, rt, budget, left)? { return Ok(Step::Next(res)); }
                if let Some(s) = step_or_pass(step_bridged(x, rt, budget, left)?, |x2| BTerm::app((**f).clone(), x2)) { return Ok(s); }
            } else if contains_pid(s_raw) {
                if let Some(s) = step_or_pass(step_bridged(s_raw, rt, budget, left)?, |s2| BTerm::app(BTerm::app((**op).clone(), s2), (**x).clone())) { return Ok(s); }
            }
            if *n > BigUint::one() && matches!(s_raw.as_ref(), BTerm::Lam(_)) && !has_free_var_ge(s_raw, 0) && !has_free_var_ge(x, 0) {
                return step_iter_nat(n, s_raw, x, rt, budget, left);
            }
        } else if is_y(op) {
            // Rule B4 (`while (r_g)` with certified `NonTerminating`) & iterative general `Y` loop.
            if let BTerm::Lam(o) = s_raw.as_ref() {
                if let BTerm::Lam(b) = o.as_ref() {
                    if let Some((pid, g)) = extract_guarded(b, true, rt) {
                        if let Some(vals) = extract_tuple_vals(x, rt.irs[pid].width, rt, budget, left)? {
                            return match rt.first_zero_until(pid, &vals, &BigUint::from(UNBOUNDED_WHILE_HORIZON), g)? {
                                StopResult::Never => { rt.stats.blind_calls += 1; Ok(Step::Done(EvalStatus::NonTerminating)) }
                                StopResult::UpTo(_) => Ok(Step::Done(EvalStatus::StepLimit)),
                                StopResult::Found(t) => {
                                    let tb = t.to_biguint();
                                    let out = if tb.is_zero() { vals } else { rt.step_n_with_stop(pid, &vals, &tb, Some(g))? };
                                    Ok(Step::Next(make_church_tuple(&out)))
                                }
                            };
                        }
                        return Ok(step_bridged(x, rt, budget, left)?.map(|x2| BTerm::app((**f).clone(), x2)));
                    }
                    if uses_var(b, 0) { if let Some(s) = step_or_pass(step_bridged(x, rt, budget, left)?, |x2| BTerm::app((**f).clone(), x2)) { return Ok(s); } }
                    let BTerm::Lam(b1) = o.subst(0, f) else { unreachable!() };
                    return Ok(Step::Next(b1.subst(0, x)));
                }
            }
            if let Step::Next(s2) = step_bridged(s_raw, rt, budget, left)? { return Ok(Step::Next(BTerm::app(BTerm::app((**op).clone(), s2), (**x).clone()))); }
        }
    }
    // Rules B2 (fused stepper `λs. s P_i^m`) & A (saturated `T = 1` CPS PID dispatch).
    if let Some((pid, mult)) = matches!(f.as_ref(), BTerm::Lam(_)).then(|| extract_stepper(f)).flatten().filter(|(_, m)| *m > BigUint::one()) {
        if let Some(res) = dispatch_stepper(pid, &mult, None, x, rt, budget, left)? { return Ok(Step::Next(res)); }
    }
    let (head, args) = collect_spine(term);
    if let BTerm::Pid(pid) = head {
        if *pid >= rt.irs.len() { return Err(format!("PID index {pid} out of range")); }
        if args.len() == rt.irs[*pid].width {
            if let Some(vals) = read_nats(&args, rt, budget, left)? { return Ok(Step::Next(make_church_tuple(&rt.step_n_with_stop(*pid, &vals, &BigUint::one(), None)?))); }
        }
    }
    // Rule C: Pure-beta + Church Nat + constant-lambda + AddK/Acc fast paths.
    match f.as_ref() {
        BTerm::Lam(b) => Ok(Step::Next(b.subst(0, x))),
        BTerm::AddK(k) => match x.as_ref() { BTerm::Acc(v) => Ok(Step::Next(BTerm::Acc(v + k))), _ => Ok(step_bridged(x, rt, budget, left)?.map(|x2| BTerm::app((**f).clone(), x2))) },
        BTerm::Nat(n) if n.is_zero() => Ok(Step::Next(BTerm::identity())),
        BTerm::Nat(n) => match x.as_ref() {
            BTerm::AddK(k) => Ok(Step::Next(BTerm::AddK(n * k))),
            _ if is_const_or_id_lam(x) => Ok(Step::Next((**x).clone())),
            BTerm::App(op2, g) if matches!(op2.as_ref(), BTerm::Nat(_)) => { let BTerm::Nat(m) = op2.as_ref() else { unreachable!() }; Ok(Step::Next(BTerm::app(BTerm::Nat(n * m), (**g).clone()))) }
            BTerm::Nat(m) if m.is_zero() || m.is_one() || n.is_one() => Ok(Step::Next(BTerm::Nat(m.clone()))),
            BTerm::Nat(m) => Ok(n.to_u32().filter(|&e| m.bits().saturating_mul(u64::from(e)) <= budget.max_pow_bits).map_or(Step::Done(EvalStatus::ExpandLimit), |e| Step::Next(BTerm::Nat(m.pow(e))))),
            _ => {
                if contains_pid(x) { if let Step::Next(x2) = step_bridged(x, rt, budget, left)? { return Ok(Step::Next(BTerm::app((**f).clone(), x2))); } }
                if let Some(n64) = n.to_u64().filter(|&v| v <= budget.max_nat_expand) { let xs = x.shift(1, 0); return Ok(Step::Next(BTerm::lam((0..n64).fold(BTerm::Var(0), |b, _| BTerm::app(xs.clone(), b))))); }
                Ok(step_or_pass(step_bridged(x, rt, budget, left)?, |x2| BTerm::app((**f).clone(), x2)).unwrap_or(Step::Done(EvalStatus::ExpandLimit)))
            }
        },
        _ => match step_bridged(f, rt, budget, left)? { Step::Done(EvalStatus::NormalForm) => Ok(step_bridged(x, rt, budget, left)?.map(|x2| BTerm::app((**f).clone(), x2))), other => Ok(other.map(|f2| BTerm::app(f2, (**x).clone()))) },
    }
}

fn normalize_bterm_inner(mut term: BTerm, rt: &mut RunCtx<'_>, budget: &EvalBudget, left: &mut usize) -> Result<(BTerm, EvalStatus), String> {
    loop {
        let (sz, dp) = term.size_and_depth();
        if sz > budget.max_nodes || dp > budget.max_depth { return Ok((term, EvalStatus::NodeLimit)); }
        if *left == 0 { return Ok((term, EvalStatus::StepLimit)); }
        match step_bridged(&term, rt, budget, left)? { Step::Next(n) => { *left = left.saturating_sub(1); term = n; } Step::Done(st) => return Ok((term, st)) }
    }
}
fn bterm_as_nat_inner(term: &BTerm, rt: &mut RunCtx<'_>, budget: &EvalBudget, left: &mut usize) -> Result<Option<BigUint>, String> {
    if let BTerm::Nat(n) = term { return Ok(Some(n.clone())); }
    if has_free_var_ge(term, 0) { return Ok(None); }
    let (res, st) = normalize_bterm_inner(BTerm::app(BTerm::app(term.clone(), BTerm::AddK(BigUint::one())), BTerm::Acc(BigUint::zero())), rt, budget, left)?;
    Ok((st == EvalStatus::NormalForm).then_some(if let BTerm::Acc(v) = res { Some(v) } else { None }).flatten())
}
fn subst_env_bterm(term: &BTerm, env: &[BTerm]) -> BTerm { env.iter().enumerate().rev().fold(term.clone(), |c, (i, v)| if i == 0 { c.subst(0, v) } else { c.subst(0, &v.shift(i as i32, 0)) }) }
fn eval_bterm_ctx(term: BTerm, rt: &mut RunCtx<'_>, budget: EvalBudget) -> Result<(BTerm, EvalStatus), String> { normalize_bterm_inner(term, rt, &budget, &mut { budget.max_steps }) }
fn eval_bridged_func_ctx(bf: &BridgedFunc, args: &[BTerm], rt: &mut RunCtx<'_>, budget: EvalBudget) -> Result<Vec<(BTerm, EvalStatus)>, String> {
    if args.len() as u64 != bf.func.arity { return Err(format!("expected {} args, got {}", bf.func.arity, args.len())); }
    let mut env = args.to_vec();
    for (i, assign) in bf.func.assigns.iter().enumerate() {
        if !expr_within_budget(assign, &budget) { return Ok(vec![(BTerm::identity(), EvalStatus::NodeLimit); bf.func.returns.len()]); }
        env.push(eval_bterm_ctx(subst_env_bterm(&BTerm::from_expr_with_ctx(assign, rt.irs.len(), bf.func.arity + i as u64)?, &env), rt, budget)?.0);
    }
    let ret_ctx = bf.func.arity + bf.func.assigns.len() as u64;
    bf.func.returns.iter().map(|ret| if !expr_within_budget(ret, &budget) { Ok((BTerm::identity(), EvalStatus::NodeLimit)) }
        else { eval_bterm_ctx(subst_env_bterm(&BTerm::from_expr_with_ctx(ret, rt.irs.len(), ret_ctx)?, &env), rt, budget) }).collect()
}

pub fn eval_bterm_status_with_runtime(term: BTerm, rt: &mut BlindRuntime, budget: EvalBudget) -> Result<(BTerm, EvalStatus), String> { eval_bterm_ctx(term, &mut rt.ctx(), budget) }
pub fn eval_bterm_with_runtime(term: BTerm, rt: &mut BlindRuntime, budget: EvalBudget) -> Result<BTerm, String> { Ok(eval_bterm_status_with_runtime(term, rt, budget)?.0) }
pub fn eval_bridged_with_runtime(expr: &Expr, rt: &mut BlindRuntime, budget: EvalBudget) -> Result<BTerm, String> { if !expr_within_budget(expr, &budget) { return Err("expression exceeds EvalBudget".to_string()); } eval_bterm_with_runtime(BTerm::from_expr(expr, rt.len())?, rt, budget) }
pub fn eval_bridged_expr(be: &BridgedExpr, budget: EvalBudget) -> Result<(BTerm, BlindStats), String> { let mut rt = BlindRuntime::new(&be.pids)?; Ok((eval_bridged_with_runtime(&be.expr, &mut rt, budget)?, rt.stats)) }
pub fn eval_bridged_func_with_runtime(bf: &BridgedFunc, args: &[BTerm], rt: &mut BlindRuntime, budget: EvalBudget) -> Result<Vec<BTerm>, String> { Ok(eval_bridged_func_ctx(bf, args, &mut rt.ctx(), budget)?.into_iter().map(|(t, _)| t).collect()) }
pub fn eval_bridged_func(bf: &BridgedFunc, args: &[BTerm], budget: EvalBudget) -> Result<(Vec<BTerm>, BlindStats), String> { let mut rt = BlindRuntime::new(&bf.pids)?; Ok((eval_bridged_func_with_runtime(bf, args, &mut rt, budget)?, rt.stats)) }
#[must_use] pub fn bterm_as_nat(term: &BTerm, rt: &mut BlindRuntime, budget: EvalBudget) -> Option<BigUint> { bterm_as_nat_inner(term, &mut rt.ctx(), &budget, &mut { budget.max_steps }).ok().flatten() }
pub fn eval_bterm_with_pool(term: BTerm, rt: &mut BorrowedBlindRuntime<'_>, budget: EvalBudget) -> Result<(BTerm, EvalStatus), String> { eval_bterm_ctx(term, &mut rt.ctx(), budget) }
pub fn eval_bridged_with_pool(expr: &Expr, rt: &mut BorrowedBlindRuntime<'_>, budget: EvalBudget) -> Result<(BTerm, EvalStatus), String> { if !expr_within_budget(expr, &budget) { return Ok((BTerm::identity(), EvalStatus::NodeLimit)); } eval_bterm_with_pool(BTerm::from_expr(expr, rt.len())?, rt, budget) }
pub fn eval_bridged_func_with_pool(bf: &BridgedFunc, args: &[BTerm], rt: &mut BorrowedBlindRuntime<'_>, budget: EvalBudget) -> Result<Vec<(BTerm, EvalStatus)>, String> { eval_bridged_func_ctx(bf, args, &mut rt.ctx(), budget) }
#[must_use] pub fn bterm_as_nat_with_pool(term: &BTerm, rt: &mut BorrowedBlindRuntime<'_>, budget: EvalBudget) -> Option<BigUint> { bterm_as_nat_inner(term, &mut rt.ctx(), &budget, &mut { budget.max_steps }).ok().flatten() }

#[cfg(test)]
mod tests {
    use super::*;
    use blind_codec::{encode, Node as BNode, Row};
    use blind_ir::{region_from_flat_ops, CompactOp};
    fn nat(n: u64) -> BTerm { BTerm::Nat(BigUint::from(n)) }
    fn app(l: BTerm, r: BTerm) -> BTerm { BTerm::app(l, r) }
    fn lam(b: BTerm) -> BTerm { BTerm::lam(b) }
    fn v(i: u32) -> BTerm { BTerm::Var(i) }
    fn stepper(pid: usize) -> BTerm { lam(app(v(0), BTerm::Pid(pid))) }
    fn tuple(vs: &[u64]) -> BTerm { lam(vs.iter().fold(v(0), |a, &x| app(a, nat(x)))) }
    fn proj(w: usize, i: usize) -> BTerm { (0..w).fold(v((w - 1 - i) as u32), |t, _| lam(t)) }
    fn y_comb() -> BTerm { let h = lam(app(v(1), app(v(0), v(0)))); lam(app(h.clone(), h)) }
    fn countdown_ir() -> Arc<RegionIr> { region_from_flat_ops(vec![CompactOp::from_slices(&[0, 1], &[], &[2]), CompactOp::from_slices(&[2], &[], &[1]), CompactOp::from_slices(&[1], &[], &[2]), CompactOp::from_slices(&[2], &[], &[1, 3])], 4) }
    #[test] fn cps_t1_add_pid() {
        let mut rt = BlindRuntime::from_irs(vec![BigUint::one()], vec![region_from_flat_ops(vec![CompactOp::from_slices(&[0], &[], &[2]), CompactOp::from_slices(&[1], &[], &[2])], 3)]);
        assert_eq!(bterm_as_nat(&app(app(app(app(BTerm::Pid(0), nat(10)), nat(20)), nat(0)), proj(3, 2)), &mut rt, EvalBudget::default()), Some(BigUint::from(30u32)));
        assert_eq!((rt.stats.blind_calls, rt.stats.blind_t1_calls, rt.stats.blind_tn_calls, rt.stats.total_logical_steps), (1, 1, 0, BigUint::one()));
    }
    #[test] fn fib_16m_single_tn_call_and_fused_mul_twice() {
        let fib_ir = region_from_flat_ops(vec![CompactOp::from_slices(&[0], &[], &[2]), CompactOp::from_slices(&[1], &[], &[0, 2]), CompactOp::from_slices(&[2], &[], &[1])], 3);
        let mut rt = BlindRuntime::from_irs(vec![BigUint::one()], vec![fib_ir]);
        let BTerm::Nat(fib_16m) = eval_bterm_with_runtime(app(app(app(nat(16_000_000), stepper(0)), tuple(&[0, 1, 0])), proj(3, 0)), &mut rt, EvalBudget::default()).unwrap() else { panic!("expected Nat") };
        assert!(fib_16m.bits() > 11_000_000 && fib_16m.bits() < 11_200_000);
        let (mul, twice) = (lam(lam(lam(app(v(2), app(v(1), v(0)))))), lam(lam(app(v(1), app(v(1), v(0))))));
        let t2 = app(app(app(app(app(mul, nat(1_000_000)), nat(4)), app(twice.clone(), app(twice, stepper(0)))), tuple(&[0, 1, 0])), proj(3, 0));
        assert_eq!(eval_bterm_with_runtime(t2, &mut rt, EvalBudget::default()).unwrap(), BTerm::Nat(fib_16m));
        assert_eq!((rt.stats.blind_calls, rt.stats.blind_tn_calls, rt.stats.total_logical_steps), (2, 2, BigUint::from(32_000_000u64)));
    }
    #[test] fn trillion_step_l0_counter_in_one_call() {
        let tree = vec![BNode::Ordinary(Row::new(&[0u32][..], &[3u32][..], &[1u32, 2][..])), BNode::Ordinary(Row::new(&[2u32][..], &[3u32][..], &[0u32][..]))];
        let (pid_nat, order) = encode(&tree, &Limits::default()).unwrap();
        let (pid, orig, t12) = (pid_nat.to_biguint(), [1u64, 0, 0, 1], 1_000_000_000_000u64);
        let tbody = order.iter().fold(v(0), |a, &o| app(a, nat(orig[o as usize])));
        let expr = bterm_to_expr(&app(app(app(nat(t12), stepper(0)), lam(tbody)), proj(4, order.iter().position(|&x| x == 1).unwrap())), 1).unwrap();
        let (out, stats) = eval_bridged_expr(&BridgedExpr { pids: vec![pid], expr }, EvalBudget::default()).unwrap();
        assert_eq!((out, stats.blind_calls, stats.blind_tn_calls, stats.total_logical_steps), (nat(t12), 1, 1, BigUint::from(t12)));
    }
    #[test] fn zero_conservation_shortcut_is_o1() {
        let mut rt = BlindRuntime::from_irs(vec![BigUint::one()], vec![region_from_flat_ops(vec![CompactOp::from_slices(&[0], &[], &[1, 2])], 3)]);
        let t12 = 1_000_000_000_000u64;
        assert_eq!(eval_bterm_with_runtime(app(app(nat(t12), stepper(0)), tuple(&[0, 0, 0])), &mut rt, EvalBudget::default()).unwrap(), tuple(&[0, 0, 0]));
        assert_eq!((rt.stats.zero_shortcuts, rt.stats.blind_calls, rt.stats.total_logical_steps), (1, 0, BigUint::from(t12)));
    }
    #[test] fn constant_lambda_fast_path_10e50() {
        let mut rt = BlindRuntime::from_irs(vec![], vec![]);
        let (mut left, term) = (10usize, app(app(BTerm::Nat(BigUint::from(10u32).pow(50)), lam(nat(42))), nat(99)));
        assert_eq!(normalize_bterm_inner(term, &mut rt.ctx(), &EvalBudget::default(), &mut left).unwrap(), (nat(42), EvalStatus::NormalForm));
        assert_eq!(10 - left, 2);
    }
    #[test] fn rule_b3_bounded_guarded_for_while_trillion() {
        let (mut pool, pids, irs, t_halt, t_bound) = (default_pool(), vec![BigUint::one()], vec![countdown_ir()], 500_000_000_000u64, 1_000_000_000_000u64);
        let (mut rt, gstep) = (BorrowedBlindRuntime::new(&mut pool, &pids, &irs), lam(app(app(app(v(0), proj(4, 0)), lam(app(v(1), BTerm::Pid(0)))), v(0))));
        let expr = bterm_to_expr(&app(app(app(nat(t_bound), gstep), tuple(&[t_halt, 1, 0, 0])), proj(4, 3)), 1).unwrap();
        assert_eq!(eval_bridged_with_pool(&expr, &mut rt, EvalBudget::default()).unwrap(), (nat(t_halt), EvalStatus::NormalForm));
        assert_eq!((rt.stats.blind_calls, rt.stats.blind_tn_calls, rt.stats.total_logical_steps), (1, 1, BigUint::from(t_halt)));
    }
    #[test] fn rule_b4_unbounded_while_halts_and_proves_never() {
        let (mut pool, pids, irs, t_halt) = (default_pool(), vec![BigUint::one()], vec![countdown_ir()], 500_000_000_000u64);
        let mk = |g| lam(lam(app(app(app(v(0), proj(4, g)), lam(app(v(2), app(v(1), BTerm::Pid(0))))), v(0))));
        let mut rt1 = BorrowedBlindRuntime::new(&mut pool, &pids, &irs);
        assert_eq!(eval_bterm_with_pool(app(app(app(y_comb(), mk(0)), tuple(&[t_halt, 1, 0, 0])), proj(4, 3)), &mut rt1, EvalBudget::default()).unwrap(), (nat(t_halt), EvalStatus::NormalForm));
        assert_eq!((rt1.stats.blind_calls, rt1.stats.blind_tn_calls, rt1.stats.total_logical_steps), (1, 1, BigUint::from(t_halt)));
        let mut rt2 = BorrowedBlindRuntime::new(&mut pool, &pids, &irs);
        assert_eq!(eval_bterm_with_pool(app(app(app(y_comb(), mk(1)), tuple(&[t_halt, 1, 0, 0])), proj(4, 3)), &mut rt2, EvalBudget::default()).unwrap().1, EvalStatus::NonTerminating);
    }
    #[test] fn general_iterative_while_gcd() {
        let r = |s: &[u32], g: &[u32], t: &[u32]| BNode::Ordinary(Row::new(s, g, t));
        let dm = vec![r(&[0], &[], &[2, 3]), BNode::Call { header: Row::new(&[3u32][..], &[5u32][..], &[][..]), body: vec![
            r(&[2, 1], &[], &[6]), r(&[4], &[], &[7, 8]), r(&[8], &[], &[4]), r(&[7], &[1], &[10]),
            r(&[6], &[1], &[2, 9]), r(&[6], &[], &[1]), r(&[9], &[], &[1]), r(&[5], &[], &[10]), r(&[7], &[], &[5, 11]),
        ]}];
        let (pid_nat, order) = encode(&dm, &Limits::default()).unwrap();
        let dm_call = order.iter().fold(BTerm::Pid(0), |a, &x| app(a, match x { 0 => v(1), 1 => v(0), 4 | 5 => nat(1), _ => nat(0) }));
        let mod_fn = lam(lam(app(dm_call, proj(order.len(), order.iter().position(|&x| x == 2).unwrap()))));
        let step = lam(app(v(0), lam(lam(lam(app(app(v(0), v(1)), app(app(mod_fn, v(2)), v(1))))))));
        let rec_gcd = lam(lam(app(app(app(v(0), proj(2, 1)), lam(app(v(2), app(step.clone(), v(1))))), v(0))));
        let gstep = lam(app(app(app(v(0), proj(2, 1)), lam(app(step, v(1)))), v(0)));
        let mut rt = BlindRuntime::new(&[pid_nat.to_biguint()]).unwrap();
        assert_eq!(eval_bterm_status_with_runtime(app(app(app(y_comb(), rec_gcd), tuple(&[48, 18])), proj(2, 0)), &mut rt, EvalBudget::default()).unwrap(), (nat(6), EvalStatus::NormalForm));
        assert_eq!(eval_bterm_status_with_runtime(app(app(app(nat(300), gstep), tuple(&[48, 18])), proj(2, 0)), &mut rt, EvalBudget::default()).unwrap(), (nat(6), EvalStatus::NormalForm));
        assert_eq!(rt.stats.blind_calls, 6);
    }
}
