//! Live `Blind::Pool` CPS execution & `T = n` state-loop acceleration bridge for `PEID` / `PFID`.
//!
//! Imported `PID`s (`0..p-1`) use explicit [`BTerm::Pid`] nodes so they stay capture-free under
//! De Bruijn shifting/substitution. Zero floating-point arithmetic (`0` floats). `wasm32`-clean.

use crate::eval::{expr_within_budget, EvalBudget};
use blind_bigint::Nat;
use blind_codec::Limits;
use blind_core::{Pool, PoolConfig};
use blind_ir::RegionIr;
use num_bigint::BigUint;
use num_traits::{One, ToPrimitive, Zero};
use pimp_codec::{BridgedExpr, BridgedFunc, Expr, Node, NodeKind};
use std::sync::Arc;

const DEFAULT_BRIDGE_MAX_VALUE_BITS: u64 = 1 << 26;

/// Execution telemetry collected across [`BlindRuntime::step_n`] calls.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct BlindStats {
    pub blind_calls: u64,
    pub blind_t1_calls: u64,
    pub blind_tn_calls: u64,
    pub total_logical_steps: BigUint,
    pub zero_shortcuts: u64,
}

/// Live `Blind::Pool` runtime holding analyzed `RegionIr`s for a `PEID`/`PFID` `PID` table.
pub struct BlindRuntime {
    pool: Pool,
    pids: Vec<BigUint>,
    irs: Vec<Arc<RegionIr>>,
    pub stats: BlindStats,
}

fn default_pool_config() -> PoolConfig {
    let mut cfg = PoolConfig::default();
    cfg.bit_budget.max_value_bits = Some(DEFAULT_BRIDGE_MAX_VALUE_BITS);
    cfg
}

impl BlindRuntime {
    pub fn new(pids: &[BigUint]) -> Result<Self, String> { Self::with_config(pids, default_pool_config()) }

    pub fn with_config(pids: &[BigUint], config: PoolConfig) -> Result<Self, String> {
        let (mut pool, limits, mut irs) = (Pool::new(config), Limits::default(), Vec::with_capacity(pids.len()));
        for p in pids {
            irs.push(pool.analyze(&Nat::from_biguint(p.clone()), &limits, None)
                .map_err(|e| format!("blind analyze PID {p}: {e}"))?);
        }
        Ok(Self { pool, pids: pids.to_vec(), irs, stats: BlindStats::default() })
    }

    #[must_use]
    pub fn from_irs(pids: Vec<BigUint>, irs: Vec<Arc<RegionIr>>) -> Self {
        let mut pool = Pool::new(default_pool_config());
        for ir in &irs { pool.intern_ir(Arc::clone(ir)); }
        Self { pool, pids, irs, stats: BlindStats::default() }
    }

    #[must_use] pub fn len(&self) -> usize { self.irs.len() }
    #[must_use] pub fn is_empty(&self) -> bool { self.irs.is_empty() }
    #[must_use] pub fn pids(&self) -> &[BigUint] { &self.pids }
    #[must_use] pub fn width(&self, pid_idx: usize) -> usize { self.irs[pid_idx].width }
    #[must_use] pub fn pool(&self) -> &Pool { &self.pool }
    pub fn pool_mut(&mut self) -> &mut Pool { &mut self.pool }

    /// Execute `steps` logical ticks of `PID` `pid_idx` from `initial` via `Blind::Pool`.
    pub fn step_n(&mut self, pid_idx: usize, initial: &[BigUint], steps: &BigUint) -> Result<Vec<BigUint>, String> {
        let ir = self.irs.get(pid_idx).ok_or_else(|| format!("PID index {pid_idx} out of range"))?;
        let width = ir.width;
        if initial.len() != width { return Err(format!("PID #{pid_idx} expects {width} inputs, got {}", initial.len())); }
        if steps.is_zero() { return Ok(initial.to_vec()); }
        if initial.iter().all(Zero::is_zero) {
            self.stats.zero_shortcuts += 1;
            self.stats.total_logical_steps += steps;
            return Ok(vec![BigUint::zero(); width]);
        }
        let init_nat: Vec<Nat> = initial.iter().map(|v| Nat::from_biguint(v.clone())).collect();
        let ir_arc = Arc::clone(ir);
        let res = self.pool.evaluate(&ir_arc, &init_nat, &Nat::from_biguint(steps.clone()), None)
            .map_err(|e| format!("blind evaluate PID #{pid_idx}: {e}"))?;
        self.stats.blind_calls += 1;
        if steps.is_one() { self.stats.blind_t1_calls += 1; } else { self.stats.blind_tn_calls += 1; }
        self.stats.total_logical_steps += steps;
        Ok(res.values.iter().map(Nat::to_biguint).collect())
    }
}

/// Bridged De Bruijn lambda + native Church `Nat` + capture-free `Pid(i)` AST.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum BTerm {
    Var(u32), Lam(Box<BTerm>), App(Box<BTerm>, Box<BTerm>),
    Nat(BigUint), Pid(usize), AddK(BigUint), Acc(BigUint),
}

impl BTerm {
    #[must_use] pub fn identity() -> Self { Self::lam(Self::Var(0)) }
    #[must_use] pub fn lam(b: Self) -> Self { Self::Lam(Box::new(b)) }
    #[must_use] pub fn app(l: Self, r: Self) -> Self { Self::App(Box::new(l), Box::new(r)) }

    pub fn from_expr_with_ctx(expr: &Expr, num_pids: usize, extra_ctx: u64) -> Result<Self, String> {
        let p = u64::try_from(num_pids).map_err(|_| "PID table too large".to_string())?;
        let base_d = p.checked_add(extra_ctx).ok_or_else(|| "context depth overflow".to_string())?;
        fn go(expr: &Expr, idx: usize, d: u64, p: u64) -> Result<(BTerm, usize), String> {
            let node = expr.nodes.get(idx).ok_or_else(|| "truncated Expr node".to_string())?;
            let d_in = d.checked_add(node.k).ok_or_else(|| "lambda depth overflow".to_string())?;
            let (mut term, nxt) = match &node.kind {
                NodeKind::Var(v) if *v < p => (BTerm::Pid(*v as usize), idx + 1),
                NodeKind::Var(v) => {
                    let db = d_in.checked_sub(1).and_then(|t| t.checked_sub(*v)).and_then(|x| u32::try_from(x).ok())
                        .ok_or_else(|| format!("invalid De Bruijn level {v} at depth {d_in}"))?;
                    (BTerm::Var(db), idx + 1)
                }
                NodeKind::Nat(c) => (BTerm::Nat(c.clone()), idx + 1),
                NodeKind::App { .. } => {
                    let (lt, r_idx) = go(expr, idx + 1, d_in, p)?;
                    let (rt, nxt) = go(expr, r_idx, d_in, p)?;
                    (BTerm::app(lt, rt), nxt)
                }
            };
            for _ in 0..node.k { term = BTerm::lam(term); }
            Ok((term, nxt))
        }
        Ok(go(expr, 0, base_d, p)?.0)
    }

    pub fn from_expr(expr: &Expr, num_pids: usize) -> Result<Self, String> { Self::from_expr_with_ctx(expr, num_pids, 0) }

    #[must_use]
    pub fn shift(&self, delta: i32, cutoff: u32) -> Self {
        if delta == 0 { return self.clone(); }
        match self {
            Self::Var(i) if *i >= cutoff => Self::Var((*i as i64 + i64::from(delta)) as u32),
            Self::Lam(b) => Self::lam(b.shift(delta, cutoff + 1)),
            Self::App(l, r) => Self::app(l.shift(delta, cutoff), r.shift(delta, cutoff)),
            _ => self.clone(),
        }
    }

    #[must_use]
    pub fn subst(&self, idx: u32, val: &BTerm) -> Self {
        match self {
            Self::Var(i) if *i == idx => val.clone(),
            Self::Var(i) if *i > idx => Self::Var(*i - 1),
            Self::Lam(b) => Self::lam(b.subst(idx + 1, &val.shift(1, 0))),
            Self::App(l, r) => Self::app(l.subst(idx, val), r.subst(idx, val)),
            _ => self.clone(),
        }
    }

    #[must_use]
    pub fn size_and_depth(&self) -> (usize, usize) {
        let (mut count, mut max_d, mut stack) = (0usize, 0usize, vec![(self, 1usize)]);
        while let Some((node, d)) = stack.pop() {
            (count, max_d) = (count + 1, max_d.max(d));
            if let Self::Lam(b) = node { stack.push((b, d + 1)); }
            else if let Self::App(l, r) = node { stack.push((r, d + 1)); stack.push((l, d + 1)); }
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
        let (d_in, lam_depth) = (d.checked_add(k)?, d.checked_add(k)?.checked_sub(p)?);
        match term {
            BTerm::Var(i) if u64::from(*i) < lam_depth => { out.push(Node { k, kind: NodeKind::Var(d_in - 1 - u64::from(*i)) }); Some(()) }
            BTerm::Pid(i) if u64::try_from(*i).ok().is_some_and(|lv| lv < p) => { out.push(Node { k, kind: NodeKind::Var(*i as u64) }); Some(()) }
            BTerm::Nat(c) => { out.push(Node { k, kind: NodeKind::Nat(c.clone()) }); Some(()) }
            BTerm::App(l, r) => {
                let pos = out.len();
                out.push(Node { k, kind: NodeKind::App { right: 0 } });
                go(l, d_in, p, out)?;
                let rp = out.len();
                if let NodeKind::App { right } = &mut out[pos].kind { *right = rp; }
                go(r, d_in, p, out)
            }
            _ => None,
        }
    }
    let mut nodes = Vec::new();
    go(term, p, p, &mut nodes)?;
    Some(Expr { nodes })
}

fn any_leaf(t: &BTerm, d: u32, p: &impl Fn(&BTerm, u32) -> bool) -> bool {
    match t { BTerm::Lam(b) => any_leaf(b, d + 1, p), BTerm::App(l, r) => any_leaf(l, d, p) || any_leaf(r, d, p), x => p(x, d) }
}
fn has_free_var_ge(t: &BTerm, d: u32) -> bool { any_leaf(t, d, &|x, d| matches!(x, BTerm::Var(v) if *v >= d)) }
fn uses_var(t: &BTerm, tgt: u32) -> bool { any_leaf(t, tgt, &|x, d| matches!(x, BTerm::Var(v) if *v == d)) }
fn contains_pid(t: &BTerm) -> bool { any_leaf(t, 0, &|x, _| matches!(x, BTerm::Pid(_))) }

fn collect_spine(mut t: &BTerm) -> (&BTerm, Vec<&BTerm>) {
    let mut args = Vec::new();
    while let BTerm::App(l, r) = t { args.push(r.as_ref()); t = l; }
    args.reverse();
    (t, args)
}

fn make_church_tuple(vals: &[BigUint]) -> BTerm {
    BTerm::lam(vals.iter().fold(BTerm::Var(0), |acc, v| BTerm::app(acc, BTerm::Nat(v.clone()))))
}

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

/// Recognize CPS steppers `λs. s P_i`, fused `m`-fold steppers `λs. s P_i^m`, and `Nat(k) stepper`.
fn extract_stepper(term: &BTerm) -> Option<(usize, BigUint)> {
    match term {
        BTerm::App(f, g) => match f.as_ref() {
            BTerm::Nat(k) => extract_stepper(g).map(|(pid, m)| (pid, k * m)),
            _ => None,
        },
        BTerm::Lam(b) => extract_lam_pipeline(b).and_then(|(p, s)| (!s.is_zero()).then_some((p?, s))),
        _ => None,
    }
}

fn read_nats(
    args: &[&BTerm], rt: &mut BlindRuntime, budget: &EvalBudget, left: &mut usize,
) -> Result<Option<Vec<BigUint>>, String> {
    if args.iter().any(|a| has_free_var_ge(a, 0)) { return Ok(None); }
    let mut vals = Vec::with_capacity(args.len());
    for a in args {
        let Some(v) = bterm_as_nat_inner(a, rt, budget, left)? else { return Ok(None); };
        vals.push(v);
    }
    Ok(Some(vals))
}

fn dispatch_stepper(
    pid: usize, steps: &BigUint, state: &BTerm, rt: &mut BlindRuntime, budget: &EvalBudget, left: &mut usize,
) -> Result<Option<BTerm>, String> {
    if pid >= rt.len() { return Err(format!("PID index {pid} out of range")); }
    let BTerm::Lam(body) = state else { return Ok(None); };
    let (head, args) = collect_spine(body);
    if !matches!(head, BTerm::Var(0)) || args.len() != rt.width(pid) { return Ok(None); }
    let Some(vals) = read_nats(&args, rt, budget, left)? else { return Ok(None); };
    Ok(Some(make_church_tuple(&rt.step_n(pid, &vals, steps)?)))
}

enum Step { Stepped(BTerm), Normal, ExpandLimit }
impl Step {
    fn map(self, f: impl FnOnce(BTerm) -> BTerm) -> Self { match self { Self::Stepped(t) => Self::Stepped(f(t)), x => x } }
}

fn step_bridged(term: &BTerm, rt: &mut BlindRuntime, budget: &EvalBudget, left: &mut usize) -> Result<Step, String> {
    match term {
        BTerm::Lam(b) => Ok(step_bridged(b, rt, budget, left)?.map(BTerm::lam)),
        BTerm::App(f, x) => {
            // Rule B1: T = n CPS state-loop acceleration & curried Nat(a) (Nat(b) g) fusion.
            if let BTerm::App(op, s_raw) = f.as_ref() {
                if let BTerm::Nat(n) = op.as_ref() {
                    if n.is_zero() { return Ok(Step::Stepped(BTerm::app(BTerm::identity(), (**x).clone()))); }
                    if let BTerm::App(op2, g) = s_raw.as_ref() {
                        if let BTerm::Nat(m) = op2.as_ref() {
                            return Ok(Step::Stepped(BTerm::app(BTerm::app(BTerm::Nat(n * m), (**g).clone()), (**x).clone())));
                        }
                    }
                    if let Some((pid, mult)) = extract_stepper(s_raw) {
                        if let Some(res) = dispatch_stepper(pid, &(n * &mult), x, rt, budget, left)? { return Ok(Step::Stepped(res)); }
                        if let Step::Stepped(x2) = step_bridged(x, rt, budget, left)? { return Ok(Step::Stepped(BTerm::app((**f).clone(), x2))); }
                    } else if contains_pid(s_raw) {
                        if let Step::Stepped(s2) = step_bridged(s_raw, rt, budget, left)? {
                            return Ok(Step::Stepped(BTerm::app(BTerm::app((**op).clone(), s2), (**x).clone())));
                        }
                    }
                }
            }
            // Rule B2: Multi-step fused stepper (λs. s P_i^m) applied to Church W-tuple.
            if let Some((pid, mult)) = matches!(f.as_ref(), BTerm::Lam(_)).then(|| extract_stepper(f)).flatten().filter(|(_, m)| *m > BigUint::one()) {
                if let Some(res) = dispatch_stepper(pid, &mult, x, rt, budget, left)? { return Ok(Step::Stepped(res)); }
            }
            // Rule A: Saturated T = 1 CPS PID dispatch P_i a_0 ... a_{W-1}.
            let (head, args) = collect_spine(term);
            if let BTerm::Pid(pid) = head {
                if *pid >= rt.len() { return Err(format!("PID index {pid} out of range")); }
                if args.len() == rt.width(*pid) {
                    if let Some(vals) = read_nats(&args, rt, budget, left)? {
                        return Ok(Step::Stepped(make_church_tuple(&rt.step_n(*pid, &vals, &BigUint::one())?)));
                    }
                }
            }
            // Rule C: Standard pure-beta + Church Nat + AddK/Acc fast paths.
            match f.as_ref() {
                BTerm::Lam(b) => Ok(Step::Stepped(b.subst(0, x))),
                BTerm::AddK(k) => match x.as_ref() {
                    BTerm::Acc(v) => Ok(Step::Stepped(BTerm::Acc(v + k))),
                    _ => Ok(step_bridged(x, rt, budget, left)?.map(|x2| BTerm::app((**f).clone(), x2))),
                },
                BTerm::Nat(n) if n.is_zero() => Ok(Step::Stepped(BTerm::identity())),
                BTerm::Nat(n) => match x.as_ref() {
                    BTerm::AddK(k) => Ok(Step::Stepped(BTerm::AddK(n * k))),
                    BTerm::App(op2, g) if matches!(op2.as_ref(), BTerm::Nat(_)) => {
                        let BTerm::Nat(m) = op2.as_ref() else { unreachable!() };
                        Ok(Step::Stepped(BTerm::app(BTerm::Nat(n * m), (**g).clone())))
                    }
                    BTerm::Nat(m) if m.is_zero() || m.is_one() || n.is_one() => Ok(Step::Stepped(BTerm::Nat(m.clone()))),
                    BTerm::Nat(m) => Ok(n.to_u32()
                        .filter(|&e| m.bits().saturating_mul(u64::from(e)) <= budget.max_pow_bits)
                        .map_or(Step::ExpandLimit, |e| Step::Stepped(BTerm::Nat(m.pow(e))))),
                    _ => {
                        if contains_pid(x) {
                            if let Step::Stepped(x2) = step_bridged(x, rt, budget, left)? { return Ok(Step::Stepped(BTerm::app((**f).clone(), x2))); }
                        }
                        if let Some(n64) = n.to_u64().filter(|&v| v <= budget.max_nat_expand) {
                            let x_sh = x.shift(1, 0);
                            return Ok(Step::Stepped(BTerm::lam((0..n64).fold(BTerm::Var(0), |b, _| BTerm::app(x_sh.clone(), b)))));
                        }
                        match step_bridged(x, rt, budget, left)? {
                            Step::Stepped(x2) => Ok(Step::Stepped(BTerm::app((**f).clone(), x2))),
                            Step::Normal | Step::ExpandLimit => Ok(Step::ExpandLimit),
                        }
                    }
                },
                _ => match step_bridged(f, rt, budget, left)? {
                    Step::Normal => Ok(step_bridged(x, rt, budget, left)?.map(|x2| BTerm::app((**f).clone(), x2))),
                    other => Ok(other.map(|f2| BTerm::app(f2, (**x).clone()))),
                },
            }
        }
        _ => Ok(Step::Normal),
    }
}

fn normalize_bterm_inner(mut term: BTerm, rt: &mut BlindRuntime, budget: &EvalBudget, left: &mut usize) -> Result<(BTerm, bool), String> {
    while *left > 0 {
        let (sz, dp) = term.size_and_depth();
        if sz > budget.max_nodes || dp > budget.max_depth { return Ok((term, false)); }
        *left -= 1;
        match step_bridged(&term, rt, budget, left)? {
            Step::Stepped(next) => term = next,
            Step::Normal => return Ok((term, true)),
            Step::ExpandLimit => return Ok((term, false)),
        }
    }
    Ok((term, false))
}

fn bterm_as_nat_inner(term: &BTerm, rt: &mut BlindRuntime, budget: &EvalBudget, left: &mut usize) -> Result<Option<BigUint>, String> {
    if let BTerm::Nat(n) = term { return Ok(Some(n.clone())); }
    if has_free_var_ge(term, 0) { return Ok(None); }
    let probe = BTerm::app(BTerm::app(term.clone(), BTerm::AddK(BigUint::one())), BTerm::Acc(BigUint::zero()));
    let (res, ok) = normalize_bterm_inner(probe, rt, budget, left)?;
    Ok(ok
        .then_some(if let BTerm::Acc(v) = res { Some(v) } else { None })
        .flatten())
}

pub fn eval_bterm_with_runtime(term: BTerm, rt: &mut BlindRuntime, budget: EvalBudget) -> Result<BTerm, String> {
    let mut left = budget.max_steps;
    Ok(normalize_bterm_inner(term, rt, &budget, &mut left)?.0)
}
pub fn eval_bridged_with_runtime(expr: &Expr, rt: &mut BlindRuntime, budget: EvalBudget) -> Result<BTerm, String> {
    if !expr_within_budget(expr, &budget) { return Err("expression exceeds EvalBudget".to_string()); }
    eval_bterm_with_runtime(BTerm::from_expr(expr, rt.len())?, rt, budget)
}
pub fn eval_bridged_expr(be: &BridgedExpr, budget: EvalBudget) -> Result<(BTerm, BlindStats), String> {
    let mut rt = BlindRuntime::new(&be.pids)?;
    let out = eval_bridged_with_runtime(&be.expr, &mut rt, budget)?;
    Ok((out, rt.stats))
}
fn subst_env_bterm(term: &BTerm, env: &[BTerm]) -> BTerm {
    env.iter().enumerate().rev().fold(term.clone(), |c, (i, v)| if i == 0 { c.subst(0, v) } else { c.subst(0, &v.shift(i as i32, 0)) })
}
pub fn eval_bridged_func_with_runtime(bf: &BridgedFunc, args: &[BTerm], rt: &mut BlindRuntime, budget: EvalBudget) -> Result<Vec<BTerm>, String> {
    if args.len() as u64 != bf.func.arity { return Err(format!("expected {} args, got {}", bf.func.arity, args.len())); }
    let mut env = args.to_vec();
    for (i, assign) in bf.func.assigns.iter().enumerate() {
        if !expr_within_budget(assign, &budget) { return Err("assignment exceeds EvalBudget".to_string()); }
        let raw = BTerm::from_expr_with_ctx(assign, rt.len(), bf.func.arity + i as u64)?;
        env.push(eval_bterm_with_runtime(subst_env_bterm(&raw, &env), rt, budget)?);
    }
    let ret_ctx = bf.func.arity + bf.func.assigns.len() as u64;
    bf.func.returns.iter().map(|ret| {
        if !expr_within_budget(ret, &budget) { return Err("return expression exceeds EvalBudget".to_string()); }
        eval_bterm_with_runtime(subst_env_bterm(&BTerm::from_expr_with_ctx(ret, rt.len(), ret_ctx)?, &env), rt, budget)
    }).collect()
}
pub fn eval_bridged_func(bf: &BridgedFunc, args: &[BTerm], budget: EvalBudget) -> Result<(Vec<BTerm>, BlindStats), String> {
    let mut rt = BlindRuntime::new(&bf.pids)?;
    let outs = eval_bridged_func_with_runtime(bf, args, &mut rt, budget)?;
    Ok((outs, rt.stats))
}
#[must_use]
pub fn bterm_as_nat(term: &BTerm, rt: &mut BlindRuntime, budget: EvalBudget) -> Option<BigUint> {
    let mut left = budget.max_steps;
    bterm_as_nat_inner(term, rt, &budget, &mut left).ok().flatten()
}

#[cfg(test)]
mod tests {
    use super::*;
    use blind_codec::{encode, Node as BNode, Row};
    use blind_ir::{region_from_flat_ops, CompactOp};

    fn nat(n: u64) -> BTerm { BTerm::Nat(BigUint::from(n)) }
    fn stepper(pid: usize) -> BTerm { BTerm::lam(BTerm::app(BTerm::Var(0), BTerm::Pid(pid))) }
    fn tuple3(a: u64, b: u64, c: u64) -> BTerm { BTerm::lam(BTerm::app(BTerm::app(BTerm::app(BTerm::Var(0), nat(a)), nat(b)), nat(c))) }

    #[test]
    fn cps_t1_add_pid() {
        let ir = region_from_flat_ops(vec![CompactOp::from_slices(&[0], &[], &[2]), CompactOp::from_slices(&[1], &[], &[2])], 3);
        let mut rt = BlindRuntime::from_irs(vec![BigUint::one()], vec![ir]);
        let sel_c = BTerm::lam(BTerm::lam(BTerm::lam(BTerm::Var(0))));
        let term = BTerm::app(BTerm::app(BTerm::app(BTerm::app(BTerm::Pid(0), nat(10)), nat(20)), nat(0)), sel_c);
        assert_eq!(bterm_as_nat(&term, &mut rt, EvalBudget::default()), Some(BigUint::from(30u32)));
        assert_eq!((rt.stats.blind_calls, rt.stats.blind_t1_calls, rt.stats.blind_tn_calls, rt.stats.total_logical_steps), (1, 1, 0, BigUint::one()));
    }

    #[test]
    fn fib_16m_single_tn_call_and_fused_mul_twice() {
        let fib_ir = region_from_flat_ops(vec![
            CompactOp::from_slices(&[0], &[], &[2]), CompactOp::from_slices(&[1], &[], &[0, 2]), CompactOp::from_slices(&[2], &[], &[1]),
        ], 3);
        let sel_a = BTerm::lam(BTerm::lam(BTerm::lam(BTerm::Var(2))));
        let mut rt = BlindRuntime::from_irs(vec![BigUint::one()], vec![fib_ir]);
        let term = BTerm::app(BTerm::app(BTerm::app(nat(16_000_000), stepper(0)), tuple3(0, 1, 0)), sel_a.clone());
        let BTerm::Nat(fib_16m) = eval_bterm_with_runtime(term, &mut rt, EvalBudget::default()).unwrap() else { panic!("expected Nat") };
        assert!(fib_16m.bits() > 11_000_000 && fib_16m.bits() < 11_200_000);
        assert_eq!((rt.stats.blind_calls, rt.stats.blind_tn_calls, rt.stats.total_logical_steps.clone()), (1, 1, BigUint::from(16_000_000u64)));
        // Curried ($mul 1_000_000 4) ($twice ($twice stepper)) fuses to 1 call & hits Pool cache!
        let mul = BTerm::lam(BTerm::lam(BTerm::lam(BTerm::app(BTerm::Var(2), BTerm::app(BTerm::Var(1), BTerm::Var(0))))));
        let twice = BTerm::lam(BTerm::lam(BTerm::app(BTerm::Var(1), BTerm::app(BTerm::Var(1), BTerm::Var(0)))));
        let s4 = BTerm::app(twice.clone(), BTerm::app(twice, stepper(0)));
        let t2 = BTerm::app(BTerm::app(BTerm::app(BTerm::app(BTerm::app(mul, nat(1_000_000)), nat(4)), s4), tuple3(0, 1, 0)), sel_a);
        assert_eq!(eval_bterm_with_runtime(t2, &mut rt, EvalBudget::default()).unwrap(), BTerm::Nat(fib_16m));
        assert_eq!((rt.stats.blind_calls, rt.stats.blind_tn_calls, rt.stats.total_logical_steps), (2, 2, BigUint::from(32_000_000u64)));
    }

    #[test]
    fn trillion_step_l0_counter_in_one_call() {
        let tree = vec![BNode::Ordinary(Row::new(&[0u32][..], &[3u32][..], &[1u32, 2][..])), BNode::Ordinary(Row::new(&[2u32][..], &[3u32][..], &[0u32][..]))];
        let (pid_nat, order) = encode(&tree, &Limits::default()).unwrap();
        let (pid, orig, t12) = (pid_nat.to_biguint(), [1u64, 0, 0, 1], 1_000_000_000_000u64);
        let tbody = order.iter().fold(BTerm::Var(0), |a, &o| BTerm::app(a, nat(orig[o as usize])));
        let acc_pos = order.iter().position(|&v| v == 1).unwrap();
        let sel = BTerm::lam(BTerm::lam(BTerm::lam(BTerm::lam(BTerm::Var((3 - acc_pos) as u32)))));
        let expr = bterm_to_expr(&BTerm::app(BTerm::app(BTerm::app(nat(t12), stepper(0)), BTerm::lam(tbody)), sel), 1).unwrap();
        let (out, stats) = eval_bridged_expr(&BridgedExpr { pids: vec![pid], expr }, EvalBudget::default()).unwrap();
        assert_eq!(out, nat(t12));
        assert_eq!((stats.blind_calls, stats.blind_tn_calls, stats.total_logical_steps), (1, 1, BigUint::from(t12)));
    }

    #[test]
    fn zero_conservation_shortcut_is_o1() {
        let ir = region_from_flat_ops(vec![CompactOp::from_slices(&[0], &[], &[1, 2])], 3);
        let mut rt = BlindRuntime::from_irs(vec![BigUint::one()], vec![ir]);
        let t12 = 1_000_000_000_000u64;
        let out = eval_bterm_with_runtime(BTerm::app(BTerm::app(nat(t12), stepper(0)), tuple3(0, 0, 0)), &mut rt, EvalBudget::default()).unwrap();
        assert_eq!(out, tuple3(0, 0, 0));
        assert_eq!((rt.stats.zero_shortcuts, rt.stats.blind_calls, rt.stats.total_logical_steps), (1, 0, BigUint::from(t12)));
    }
}
