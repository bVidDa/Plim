//! Direct dual-engine execution of unified Pimp + Blind `.xd` scripts.
//!
//! Reusable [`XdSession`] keeps one persistent `Blind::Pool`, one warm `EvalSession`
//! (`Limb` + `DagEngine`), cached `RegionIr`s, and pre-compiled [`FastBlindPlan`]s with
//! automatic 3-tier fast dispatch. Zero floats (`0` floats). `wasm32`-clean.

use crate::ast::{Script, Stmt, SurfaceExpr, XdError};
use crate::blind_prog::{parse_blind_program, CompiledBlindProgram};
use crate::compile::{compile_closed_expr, compile_func_def, lower_bridged_single_output, CompiledEnv};
use blind_bigint::Nat;
use blind_codec::Limits;
use blind_core::Pool;
use blind_ir::RegionIr;
use num_bigint::BigUint;
use pimp_codec::{encode_eid, encode_fid, encode_peid, encode_pfid, format_bridged_expr, format_expr, lower_single_output, BridgedExpr, BridgedFunc, Expr, Func, Node, NodeKind};
use pimp_eval::{bterm_as_nat_with_pool, bterm_to_expr, compile_plan_to_pid, default_pool, eval_bridged_func_with_pool, eval_bridged_with_pool, eval_bterm_with_pool, eval_fast_plan_status, has_beta_redex, partial_eval_with_engine, try_fuse_expr_to_plan, try_fuse_func_to_plan, BTerm, BlindStats, BorrowedBlindRuntime, EvalBudget, EvalSession, EvalStatus, FastBlindPlan, StepSpec, SymNat, DEFAULT_UNBOUNDED_HORIZON};
use std::collections::{BTreeSet, HashMap};
use std::sync::Arc;

const LIMB_OPT_MAX_STEPS: u64 = 50_000;
const LIMB_OPT_MAX_NODES: u64 = 65_536;

/// Execution options for running a unified `.xd` script.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RunOptions { pub budget: EvalBudget, pub enable_limb_opt: bool }
impl Default for RunOptions {
    fn default() -> Self { Self { budget: EvalBudget::default(), enable_limb_opt: true } }
}

/// Combined telemetry from `Limb` partial evaluation and `Blind::Pool` execution.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct DualEngineStats {
    pub limb_steps: u64, pub limb_input_nodes: usize, pub limb_output_nodes: usize,
    pub blind_calls: u64, pub blind_t1_calls: u64, pub blind_tn_calls: u64,
    pub total_logical_steps: BigUint, pub zero_shortcuts: u64, pub fused_blind_hit: bool,
}

impl DualEngineStats {
    fn add_blind(&mut self, s: &BlindStats) {
        self.blind_calls += s.blind_calls; self.blind_t1_calls += s.blind_t1_calls;
        self.blind_tn_calls += s.blind_tn_calls; self.total_logical_steps += &s.total_logical_steps;
        self.zero_shortcuts += s.zero_shortcuts;
    }
    fn add_dual(&mut self, s: &Self) {
        self.limb_steps += s.limb_steps; self.limb_input_nodes += s.limb_input_nodes;
        self.limb_output_nodes += s.limb_output_nodes; self.blind_calls += s.blind_calls;
        self.blind_t1_calls += s.blind_t1_calls; self.blind_tn_calls += s.blind_tn_calls;
        self.total_logical_steps += &s.total_logical_steps; self.zero_shortcuts += s.zero_shortcuts;
        self.fused_blind_hit |= s.fused_blind_hit;
    }
}

/// Output of one `eval` statement together with dual-engine telemetry.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EvalOutput { pub values: Vec<EvaluatedValue>, pub stats: DualEngineStats }

/// One normalized return value with optional exact Church `Nat` readout.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EvaluatedValue { pub formatted: String, pub nat_value: Option<BigUint>, pub steps: usize, pub status: EvalStatus }

/// Classification of a top-level `$`-prefixed symbol in a `.xd` script.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SymbolKind { Program, Function, Global }

/// Compiled summary of a named Blind `program`, Pimp `function`, or `$global`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SymbolSummary {
    pub name: String, pub kind: SymbolKind, pub arity: u64, pub assigns: usize, pub outputs: usize,
    pub pids: Vec<BigUint>, pub pfid: Option<BigUint>, pub peid: Option<BigUint>,
    pub fid: Option<BigUint>, pub eid: Option<BigUint>,
}

/// Full execution result of a `.xd` script.
#[derive(Clone, Debug)]
pub struct RunReport { pub env: CompiledEnv, pub symbols: Vec<SymbolSummary>, pub outputs: Vec<EvalOutput> }

/// Reusable `.xd` execution session with persistent `Blind::Pool`, warm `EvalSession`,
/// cached `RegionIr`s, and pre-compiled [`FastBlindPlan`]s per `$function`.
pub struct XdSession {
    pub env: CompiledEnv,
    pub eval: EvalSession,
    pub pool: Pool,
    pub ir_by_pid: HashMap<BigUint, Arc<RegionIr>>,
    pub fast_plans: HashMap<String, FastBlindPlan>,
}

impl Default for XdSession { fn default() -> Self { Self::new(EvalBudget::default()) } }

fn unwind_global_call(expr: &SurfaceExpr) -> Option<(String, Vec<SurfaceExpr>)> {
    let (mut chunks, mut cur) = (Vec::new(), expr);
    while let SurfaceExpr::Call { callee, args } = cur { chunks.push(args.as_slice()); cur = callee; }
    let SurfaceExpr::Global(name) = cur else { return None };
    let mut flat = Vec::new();
    for chunk in chunks.into_iter().rev() { flat.extend(chunk.iter().cloned()); }
    Some((name.clone(), flat))
}

fn is_blind_free_surface(expr: &SurfaceExpr, env: &CompiledEnv) -> bool {
    match expr {
        SurfaceExpr::Nat(_) | SurfaceExpr::Local(_) => true,
        SurfaceExpr::Global(n) => !env.blind_progs.contains_key(n)
            && env.funcs.get(n).is_none_or(|bf| bf.pids.is_empty())
            && env.globals.get(n).is_none_or(|be| be.pids.is_empty()),
        SurfaceExpr::Lam { body, .. } | SurfaceExpr::Project { target: body, .. } => is_blind_free_surface(body, env),
        SurfaceExpr::Call { callee, args } => is_blind_free_surface(callee, env) && args.iter().all(|a| is_blind_free_surface(a, env)),
        #[allow(unreachable_patterns)]
        _ => false,
    }
}

fn plan_ir(plan: &FastBlindPlan) -> &Arc<RegionIr> {
    match plan { FastBlindPlan::SinglePid { ir, .. } | FastBlindPlan::Fused { ir, .. } => ir }
}

fn prog_to_fast_plan(prog: &CompiledBlindProgram) -> FastBlindPlan {
    let mut params = vec![None; prog.width];
    for (i, &r) in prog.params.iter().enumerate() { params[r] = Some(i); }
    let consts = prog.constants.iter().map(|(r, v)| (*r, Nat::from_biguint(v.clone()))).collect();
    FastBlindPlan::SinglePid { ir: Arc::clone(&prog.ir), params, consts, steps: StepSpec::One, stop_var: None, outputs: prog.outputs.clone() }
}

fn sym_nat_to_biguint(sn: &SymNat, max_bits: u64) -> Option<BigUint> {
    match sn { SymNat::Small(v) => Some(BigUint::from(*v)), SymNat::Big(b) => Some((**b).clone()), SymNat::Expr(_) => sn.to_biguint_bounded(max_bits) }
}

fn single_val(formatted: String, nat_value: Option<BigUint>, steps: usize, status: EvalStatus) -> Vec<EvaluatedValue> {
    vec![EvaluatedValue { formatted, nat_value, steps, status }]
}

fn tuple_vals(nats: Vec<BigUint>, steps: usize, status: EvalStatus, parens_single: bool) -> Vec<EvaluatedValue> {
    let single = parens_single && nats.len() == 1;
    nats.into_iter().map(|n| EvaluatedValue {
        formatted: if single { format!("({n})") } else { n.to_string() }, nat_value: Some(n), steps, status,
    }).collect()
}

fn extract_expr_church_tuple_nats(expr: &Expr, eval: &mut EvalSession, budget: EvalBudget) -> Option<Vec<BigUint>> {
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
    ranges.into_iter().rev().map(|(start, stop)| {
        let nodes = expr.nodes[start..stop].iter().map(|n| Some(Node {
            k: n.k,
            kind: match &n.kind {
                NodeKind::Var(0) => return None,
                NodeKind::Var(v) => NodeKind::Var(*v - 1),
                NodeKind::Nat(c) => NodeKind::Nat(c.clone()),
                NodeKind::App { right: r } => NodeKind::App { right: *r - start },
            },
        })).collect::<Option<Vec<_>>>()?;
        sym_nat_to_biguint(&eval.eval_expr_as_sym_nat(&Expr { nodes }, 0, budget)?, budget.max_pow_bits)
    }).collect()
}

fn has_free_var(term: &BTerm, depth: u32) -> bool {
    match term {
        BTerm::Var(i) => *i >= depth,
        BTerm::Lam(b) => has_free_var(b, depth + 1),
        BTerm::App(l, r) => has_free_var(l, depth) || has_free_var(r, depth),
        _ => false,
    }
}

fn extract_church_tuple_nats(term: &BTerm, rt: &mut BorrowedBlindRuntime<'_>, budget: EvalBudget) -> Option<Vec<BigUint>> {
    let BTerm::Lam(body) = term else { return None };
    let (mut args, mut cur) = (Vec::new(), body.as_ref());
    while let BTerm::App(l, r) = cur { args.push(r.as_ref()); cur = l.as_ref(); }
    if !matches!(cur, BTerm::Var(0)) || args.is_empty() { return None; }
    args.reverse();
    args.into_iter().map(|a| (!has_free_var(a, 0)).then(|| bterm_as_nat_with_pool(a, rt, budget)).flatten()).collect()
}

fn format_bterm(term: &BTerm, pids: &[BigUint]) -> String {
    if let BTerm::Nat(n) = term { return n.to_string(); }
    if let Some(expr) = bterm_to_expr(term, pids.len()) {
        return if pids.is_empty() { format_expr(&expr, 0) }
        else { format_bridged_expr(&BridgedExpr { pids: pids.to_vec(), expr }) };
    }
    format!("{term:?}")
}

fn bterm_to_values(
    term: &BTerm, status: EvalStatus, rt: &mut BorrowedBlindRuntime<'_>, budget: EvalBudget, steps: usize,
) -> Vec<EvaluatedValue> {
    if status != EvalStatus::NormalForm { return single_val(format_bterm(term, rt.pids()), None, steps, status); }
    if let Some(nat) = bterm_as_nat_with_pool(term, rt, budget) { return single_val(format_bterm(term, rt.pids()), Some(nat), steps, status); }
    if let Some(nats) = extract_church_tuple_nats(term, rt, budget) { return tuple_vals(nats, steps, status, true); }
    single_val(format_bterm(term, rt.pids()), None, steps, status)
}

fn remap_expr_pids(expr: &Expr, old_pids: &[BigUint], pid_map: &HashMap<&BigUint, u64>, shift: u64) -> Expr {
    let old_p = old_pids.len() as u64;
    Expr {
        nodes: expr.nodes.iter().map(|n| Node {
            k: n.k,
            kind: match &n.kind {
                NodeKind::Var(v) if *v < old_p => NodeKind::Var(pid_map[&old_pids[*v as usize]]),
                NodeKind::Var(v) => NodeKind::Var(*v + shift),
                other => other.clone(),
            },
        }).collect(),
    }
}

fn remap_bterm_pids(term: &BTerm, old_pids: &[BigUint], pid_map: &HashMap<&BigUint, u64>) -> BTerm {
    match term {
        BTerm::Pid(i) => BTerm::Pid(pid_map[&old_pids[*i]] as usize),
        BTerm::Lam(b) => BTerm::lam(remap_bterm_pids(b, old_pids, pid_map)),
        BTerm::App(l, r) => BTerm::app(remap_bterm_pids(l, old_pids, pid_map), remap_bterm_pids(r, old_pids, pid_map)),
        other => other.clone(),
    }
}

impl XdSession {
    /// Create a reusable [`XdSession`] with one persistent `Blind::Pool` and warm [`EvalSession`].
    #[must_use]
    pub fn new(budget: EvalBudget) -> Self {
        Self { env: CompiledEnv::default(), eval: EvalSession::new(budget), pool: default_pool(), ir_by_pid: HashMap::new(), fast_plans: HashMap::new() }
    }

    /// Return the canonical `Blind` `PID` of a `$program` directly, or lazily encode a
    /// cached [`FastBlindPlan`] via [`compile_plan_to_pid`] (`Ok(None)` if non-fusible).
    pub fn compile_function_to_pid(&self, name: &str) -> Result<Option<BigUint>, XdError> {
        if let Some(prog) = self.env.blind_progs.get(name) { return Ok(Some(prog.pid.clone())); }
        let Some(plan) = self.fast_plans.get(name) else { return Ok(None) };
        compile_plan_to_pid(plan).map(Some).map_err(|e| XdError::new(0, format!("PID encode error for '{name}': {e}")))
    }

    fn resolve_pid_irs(&mut self, pids: &[BigUint], line: usize) -> Result<Vec<Arc<RegionIr>>, XdError> {
        pids.iter().map(|pid| {
            if let Some(ir) = self.ir_by_pid.get(pid) { return Ok(Arc::clone(ir)); }
            let ir = self.pool.analyze(&Nat::from_biguint(pid.clone()), &Limits::default(), None)
                .map_err(|e| XdError::new(line, format!("blind analyze PID {pid}: {e}")))?;
            self.ir_by_pid.insert(pid.clone(), Arc::clone(&ir));
            Ok(ir)
        }).collect()
    }

    fn optimize_with_limb(&mut self, expr: &Expr, num_pids: usize, opts: RunOptions, stats: &mut DualEngineStats) -> Expr {
        if !opts.enable_limb_opt || expr.nodes.is_empty() || !has_beta_redex(expr) { return expr.clone(); }
        match partial_eval_with_engine(self.eval.limb_mut(), expr, num_pids as u64, LIMB_OPT_MAX_STEPS, LIMB_OPT_MAX_NODES) {
            Ok((residual, pstats)) => {
                stats.limb_steps += pstats.limb_steps; stats.limb_input_nodes += pstats.input_nodes;
                stats.limb_output_nodes += pstats.output_nodes; residual
            }
            Err(_) => expr.clone(),
        }
    }

    fn run_fast_plan(
        &mut self, plan: &FastBlindPlan, args: &[BigUint], mut stats: DualEngineStats, line: usize,
    ) -> Result<EvalOutput, XdError> {
        let mut bstats = BlindStats::default();
        let (vals, status) = eval_fast_plan_status(plan, args, &mut self.pool, &mut bstats, DEFAULT_UNBOUNDED_HORIZON)
            .map_err(|e| XdError::new(line, e))?;
        stats.add_blind(&bstats);
        stats.fused_blind_hit = true;
        let steps = usize::try_from(stats.limb_steps + bstats.blind_calls).unwrap_or(usize::MAX);
        let values = if status == EvalStatus::NormalForm {
            tuple_vals(vals, steps, status, false)
        } else {
            vals.into_iter().map(|n| EvaluatedValue { formatted: n.to_string(), nat_value: None, steps, status }).collect()
        };
        Ok(EvalOutput { values, stats })
    }

    fn try_build_func_plan(&mut self, bf: &BridgedFunc, opts: RunOptions, line: usize) -> Result<Option<FastBlindPlan>, XdError> {
        if bf.pids.is_empty() { return Ok(None); }
        let pid_irs = self.resolve_pid_irs(&bf.pids, line)?;
        let plan = try_fuse_func_to_plan(&bf.func, bf.pids.len(), &pid_irs).or_else(|| {
            let be = opts.enable_limb_opt.then(|| lower_bridged_single_output(bf)).flatten()?;
            if !has_beta_redex(&be.expr) { return None; }
            let (mut res, _) = partial_eval_with_engine(
                self.eval.limb_mut(), &be.expr, bf.pids.len() as u64, LIMB_OPT_MAX_STEPS, LIMB_OPT_MAX_NODES,
            ).ok()?;
            if res.nodes.first().is_some_and(|n| n.k >= bf.func.arity) {
                res.nodes[0].k -= bf.func.arity;
                try_fuse_expr_to_plan(&res, bf.pids.len(), bf.func.arity, &pid_irs)
            } else { None }
        });
        if let Some(ref p) = plan { self.pool.intern_ir(Arc::clone(plan_ir(p))); }
        Ok(plan)
    }

    fn try_eval_nat_args(
        &mut self, raw_args: &[SurfaceExpr], opts: RunOptions, line: usize,
    ) -> Result<Option<(Vec<BigUint>, DualEngineStats)>, XdError> {
        let (mut nats, mut stats) = (Vec::with_capacity(raw_args.len()), DualEngineStats::default());
        for arg in raw_args {
            if let SurfaceExpr::Nat(n) = arg { nats.push(n.clone()); continue; }
            let out = self.eval_expr(arg, opts, line)?;
            stats.add_dual(&out.stats);
            let Some(nat) = (out.values.len() == 1 && out.values[0].status == EvalStatus::NormalForm)
                .then(|| out.values[0].nat_value.clone()).flatten()
            else { return Ok(None); };
            nats.push(nat);
        }
        Ok(Some((nats, stats)))
    }

    /// Tier 0A: pure `pids.is_empty()` bypass directly through `EvalSession` (`Limb` + `DagEngine` + `limb-prove`).
    fn eval_pure_expr(&mut self, expr: &Expr, opts: RunOptions) -> EvalOutput {
        let (stats, res) = (DualEngineStats::default(), self.eval.prove_expr_if_open(expr, 0, opts.budget));
        let status = res.status;
        let values = if status != EvalStatus::NormalForm {
            single_val(res.expr.as_ref().map_or_else(|| format_expr(expr, 0), |e| format_expr(e, 0)), None, res.steps, status)
        } else if let Some(sn) = res.sym_nat.as_ref() {
            let fmt = res.expr.as_ref().map_or_else(|| sn.to_string(), |e| format_expr(e, 0));
            single_val(fmt, sym_nat_to_biguint(sn, opts.budget.max_pow_bits), res.steps, status)
        } else if let Some(nf) = res.expr.as_ref() {
            if let Some(sn) = self.eval.eval_expr_as_sym_nat(nf, 0, opts.budget) {
                single_val(format_expr(nf, 0), sym_nat_to_biguint(&sn, opts.budget.max_pow_bits), res.steps, status)
            } else if let Some(nats) = extract_expr_church_tuple_nats(nf, &mut self.eval, opts.budget) {
                tuple_vals(nats, res.steps, status, true)
            } else { single_val(format_expr(nf, 0), None, res.steps, status) }
        } else { single_val(format_expr(expr, 0), None, res.steps, status) };
        EvalOutput { values, stats }
    }

    fn eval_bridged_general(&mut self, be: &BridgedExpr, opts: RunOptions, line: usize) -> Result<EvalOutput, XdError> {
        if be.pids.is_empty() { return Ok(self.eval_pure_expr(&be.expr, opts)); }
        let (mut stats, pid_irs) = (DualEngineStats::default(), self.resolve_pid_irs(&be.pids, line)?);
        let residual = self.optimize_with_limb(&be.expr, be.pids.len(), opts, &mut stats);
        // Tier 1: fuse closed bridged residual into a single zero-closure FastBlindPlan.
        if let Some(plan) = try_fuse_expr_to_plan(&residual, be.pids.len(), 0, &pid_irs) {
            self.pool.intern_ir(Arc::clone(plan_ir(&plan)));
            return self.run_fast_plan(&plan, &[], stats, line);
        }
        // Tier 2: persistent-Pool higher-order / while / non-fusible bridged fallback.
        let mut rt = BorrowedBlindRuntime::new(&mut self.pool, &be.pids, &pid_irs);
        let (term, status) = eval_bridged_with_pool(&residual, &mut rt, opts.budget).map_err(|e| XdError::new(line, e))?;
        let steps = usize::try_from(stats.limb_steps + rt.stats.blind_calls).unwrap_or(usize::MAX);
        let values = bterm_to_values(&term, status, &mut rt, opts.budget, steps);
        stats.add_blind(&rt.stats);
        Ok(EvalOutput { values, stats })
    }

    fn eval_multi_pimp_func(
        &mut self, bf: &BridgedFunc, raw_args: &[SurfaceExpr], opts: RunOptions, line: usize,
    ) -> Result<EvalOutput, XdError> {
        let (mut stats, mut compiled_args) = (DualEngineStats::default(), Vec::with_capacity(raw_args.len()));
        let mut pid_set: BTreeSet<BigUint> = bf.pids.iter().cloned().collect();
        for arg in raw_args {
            let ae = compile_closed_expr(arg, &self.env)?;
            pid_set.extend(ae.pids.iter().cloned()); compiled_args.push(ae);
        }
        let merged_pids: Vec<BigUint> = pid_set.into_iter().collect();
        let pid_map: HashMap<&BigUint, u64> = merged_pids.iter().enumerate().map(|(i, p)| (p, i as u64)).collect();
        let pid_irs = self.resolve_pid_irs(&merged_pids, line)?;
        let opt_args: Vec<Expr> = compiled_args.iter().map(|ae| self.optimize_with_limb(&ae.expr, ae.pids.len(), opts, &mut stats)).collect();
        let mut rt = BorrowedBlindRuntime::new(&mut self.pool, &merged_pids, &pid_irs);
        let mut arg_terms = Vec::with_capacity(compiled_args.len());
        for (ae, opt) in compiled_args.iter().zip(&opt_args) {
            let raw = BTerm::from_expr(opt, ae.pids.len()).map_err(|e| XdError::new(line, e))?;
            let term = if ae.pids == merged_pids { raw } else { remap_bterm_pids(&raw, &ae.pids, &pid_map) };
            arg_terms.push(eval_bterm_with_pool(term, &mut rt, opts.budget).map_err(|e| XdError::new(line, e))?.0);
        }
        let remapped_bf = if bf.pids == merged_pids { bf.clone() } else {
            let shift = (merged_pids.len() - bf.pids.len()) as u64;
            BridgedFunc {
                pids: merged_pids.clone(),
                func: Func {
                    arity: bf.func.arity,
                    assigns: bf.func.assigns.iter().map(|e| remap_expr_pids(e, &bf.pids, &pid_map, shift)).collect(),
                    returns: bf.func.returns.iter().map(|e| remap_expr_pids(e, &bf.pids, &pid_map, shift)).collect(),
                },
            }
        };
        let outs = eval_bridged_func_with_pool(&remapped_bf, &arg_terms, &mut rt, opts.budget).map_err(|e| XdError::new(line, e))?;
        let values = outs.into_iter().map(|(term, status)| EvaluatedValue {
            formatted: format_bterm(&term, rt.pids()),
            nat_value: (status == EvalStatus::NormalForm).then(|| bterm_as_nat_with_pool(&term, &mut rt, opts.budget)).flatten(),
            steps: 0, status,
        }).collect();
        stats.add_blind(&rt.stats);
        Ok(EvalOutput { values, stats })
    }

    /// Evaluate a single surface expression using 3-tier fast dispatch on this session.
    pub fn eval_expr(&mut self, expr: &SurfaceExpr, opts: RunOptions, line: usize) -> Result<EvalOutput, XdError> {
        if let Some((name, raw_args)) = unwind_global_call(expr) {
            // Tier 0B: direct saturated call to a Blind $program or cached FastBlindPlan $function.
            let direct_plan = if let Some(prog) = self.env.blind_progs.get(&name) {
                (!prog.outputs.is_empty() && raw_args.len() == prog.params.len())
                    .then(|| (prog_to_fast_plan(prog), prog.outputs.len() > 1, true))
            } else if let Some(plan) = self.fast_plans.get(&name) {
                self.env.funcs.get(&name).filter(|bf| raw_args.len() as u64 == bf.func.arity)
                    .map(|bf| (plan.clone(), bf.func.returns.len() > 1, false))
            } else { None };
            if let Some((plan, is_multi, is_prog)) = direct_plan {
                if is_multi || raw_args.iter().all(|a| is_blind_free_surface(a, &self.env)) {
                    if let Some((nats, stats)) = self.try_eval_nat_args(&raw_args, opts, line)? {
                        return self.run_fast_plan(&plan, &nats, stats, line);
                    } else if is_multi && is_prog {
                        return Err(XdError::new(line, format!("argument to Blind program '{name}' did not evaluate to a Nat")));
                    }
                }
            }
            if let Some(bf) = self.env.funcs.get(&name).cloned() {
                if bf.func.returns.len() > 1 && raw_args.len() as u64 == bf.func.arity {
                    return self.eval_multi_pimp_func(&bf, &raw_args, opts, line);
                }
            }
        }
        let be = compile_closed_expr(expr, &self.env)?;
        self.eval_bridged_general(&be, opts, line)
    }

    /// Execute a parsed `.xd` script against this persistent session.
    pub fn exec_script(&mut self, script: &Script, opts: RunOptions) -> Result<(Vec<SymbolSummary>, Vec<EvalOutput>), XdError> {
        let (mut symbols, mut outputs) = (Vec::new(), Vec::new());
        for stmt in &script.stmts {
            match stmt {
                Stmt::Import { path, line } => return Err(XdError::new(*line, format!("unresolved import \"{path}\"; use run_script_file"))),
                Stmt::ProgramRaw { source, line, .. } => {
                    let prog = parse_blind_program(source, *line)?;
                    if self.env.has_symbol(&prog.name) { return Err(XdError::new(*line, format!("duplicate symbol '{}'", prog.name))); }
                    self.pool.intern_ir(Arc::clone(&prog.ir));
                    self.ir_by_pid.insert(prog.pid.clone(), Arc::clone(&prog.ir));
                    symbols.push(SymbolSummary {
                        name: prog.name.clone(), kind: SymbolKind::Program, arity: prog.params.len() as u64,
                        assigns: 0, outputs: prog.outputs.len(), pids: vec![prog.pid.clone()],
                        pfid: None, peid: None, fid: None, eid: None,
                    });
                    self.env.blind_progs.insert(prog.name.clone(), prog);
                }
                Stmt::Func(def) => {
                    if self.env.has_symbol(&def.name) { return Err(XdError::new(0, format!("duplicate symbol '{}'", def.name))); }
                    let bf = compile_func_def(def, &self.env)?;
                    let pfid = encode_pfid(&bf).map_err(|e| XdError::new(0, format!("PFID encode error: {e}")))?;
                    let peid = lower_bridged_single_output(&bf).map(|be| encode_peid(&be)).transpose()
                        .map_err(|e| XdError::new(0, format!("PEID encode error: {e}")))?;
                    let (fid, eid) = if bf.pids.is_empty() {
                        let fid = encode_fid(&bf.func, 0).map_err(|e| XdError::new(0, format!("FID encode error: {e}")))?;
                        let eid = lower_single_output(&bf.func).map(|e| encode_eid(&e, 0)).transpose()
                            .map_err(|e| XdError::new(0, format!("EID encode error: {e}")))?;
                        (Some(fid), eid)
                    } else { (None, None) };
                    if let Some(plan) = self.try_build_func_plan(&bf, opts, 0)? { self.fast_plans.insert(def.name.clone(), plan); }
                    symbols.push(SymbolSummary {
                        name: def.name.clone(), kind: SymbolKind::Function, arity: bf.func.arity,
                        assigns: bf.func.assigns.len(), outputs: bf.func.returns.len(), pids: bf.pids.clone(),
                        pfid: Some(pfid), peid, fid, eid,
                    });
                    self.env.funcs.insert(def.name.clone(), bf);
                }
                Stmt::Global { name, expr, line } => {
                    if self.env.has_symbol(name) { return Err(XdError::new(*line, format!("duplicate symbol '{name}'"))); }
                    let be = compile_closed_expr(expr, &self.env)?;
                    let peid = encode_peid(&be).map_err(|e| XdError::new(*line, format!("PEID encode error: {e}")))?;
                    let eid = be.pids.is_empty().then(|| encode_eid(&be.expr, 0)).transpose()
                        .map_err(|e| XdError::new(*line, format!("EID encode error: {e}")))?;
                    symbols.push(SymbolSummary {
                        name: name.clone(), kind: SymbolKind::Global, arity: 0, assigns: 0, outputs: 1,
                        pids: be.pids.clone(), pfid: None, peid: Some(peid), fid: None, eid,
                    });
                    self.env.globals.insert(name.clone(), be);
                }
                Stmt::Eval { expr, line } => outputs.push(self.eval_expr(expr, opts, *line)?),
            }
        }
        Ok((symbols, outputs))
    }
}

/// Execute a parsed unified `.xd` script with explicit [`RunOptions`] on a single [`XdSession`].
pub fn run_script_with_options(script: &Script, opts: RunOptions) -> Result<RunReport, XdError> {
    let mut session = XdSession::new(opts.budget);
    let (symbols, outputs) = session.exec_script(script, opts)?;
    Ok(RunReport { env: session.env, symbols, outputs })
}

/// Execute a parsed `.xd` script with Limb partial evaluation enabled by default.
pub fn run_script(script: &Script, budget: EvalBudget) -> Result<RunReport, XdError> {
    run_script_with_options(script, RunOptions { budget, enable_limb_opt: true })
}

/// Load a `.xd` script file with sandboxed relative `import`s and execute it.
#[cfg(not(target_arch = "wasm32"))]
pub fn run_script_file(path: &std::path::Path, opts: RunOptions) -> Result<RunReport, XdError> {
    run_script_with_options(&crate::imports::load_script_with_imports(path)?, opts)
}
