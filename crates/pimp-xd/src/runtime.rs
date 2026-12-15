//! Direct dual-engine execution of unified Pimp + Blind `.xd` scripts.
//!
//! Combines `Limb` partial evaluation (`partial_eval_with_limb`) for higher-order closure
//! erasure with `Blind::Pool` CPS & `T = n` state-loop acceleration (`BlindRuntime`).
//! Zero floating-point arithmetic (`0` floats). `wasm32`-clean.

use crate::ast::{Script, Stmt, SurfaceExpr, XdError};
use crate::blind_prog::{parse_blind_program, CompiledBlindProgram};
use crate::compile::{
    compile_closed_expr, compile_func_def, lower_bridged_single_output, CompiledEnv,
};
use num_bigint::BigUint;
use pimp_codec::{
    encode_eid, encode_fid, encode_peid, encode_pfid, format_bridged_expr, format_expr,
    lower_single_output, BridgedExpr, BridgedFunc, Expr, Func, Node, NodeKind,
};
use pimp_eval::{
    bterm_as_nat, bterm_to_expr, eval_bridged_func_with_runtime, eval_bridged_with_runtime,
    eval_bterm_with_runtime, partial_eval_with_limb, BTerm, BlindRuntime, BlindStats, EvalBudget,
    EvalStatus,
};
use std::collections::{BTreeSet, HashMap};
use std::sync::Arc;

const LIMB_OPT_MAX_STEPS: u64 = 50_000;
const LIMB_OPT_MAX_NODES: u64 = 65_536;

/// Execution options for running a unified `.xd` script.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RunOptions {
    pub budget: EvalBudget,
    pub enable_limb_opt: bool,
}

impl Default for RunOptions {
    fn default() -> Self {
        Self { budget: EvalBudget::default(), enable_limb_opt: true }
    }
}

/// Combined telemetry from `Limb` partial evaluation and `Blind::Pool` execution.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct DualEngineStats {
    pub limb_steps: u64,
    pub limb_input_nodes: usize,
    pub limb_output_nodes: usize,
    pub blind_calls: u64,
    pub blind_t1_calls: u64,
    pub blind_tn_calls: u64,
    pub total_logical_steps: BigUint,
    pub zero_shortcuts: u64,
}

impl DualEngineStats {
    fn add_blind(&mut self, s: &BlindStats) {
        self.blind_calls += s.blind_calls;
        self.blind_t1_calls += s.blind_t1_calls;
        self.blind_tn_calls += s.blind_tn_calls;
        self.total_logical_steps += &s.total_logical_steps;
        self.zero_shortcuts += s.zero_shortcuts;
    }

    fn add_dual(&mut self, s: &Self) {
        self.limb_steps += s.limb_steps;
        self.limb_input_nodes += s.limb_input_nodes;
        self.limb_output_nodes += s.limb_output_nodes;
        self.blind_calls += s.blind_calls;
        self.blind_t1_calls += s.blind_t1_calls;
        self.blind_tn_calls += s.blind_tn_calls;
        self.total_logical_steps += &s.total_logical_steps;
        self.zero_shortcuts += s.zero_shortcuts;
    }
}

/// Output of one `eval` statement together with dual-engine telemetry.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EvalOutput {
    pub values: Vec<EvaluatedValue>,
    pub stats: DualEngineStats,
}

/// One normalized return value with optional exact Church `Nat` readout.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EvaluatedValue {
    pub formatted: String,
    pub nat_value: Option<BigUint>,
    pub steps: usize,
    pub status: EvalStatus,
}

/// Classification of a top-level `$`-prefixed symbol in a `.xd` script.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SymbolKind {
    Program,
    Function,
    Global,
}

/// Compiled summary of a named Blind `program`, Pimp `function`, or `$global`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SymbolSummary {
    pub name: String,
    pub kind: SymbolKind,
    pub arity: u64,
    pub assigns: usize,
    pub outputs: usize,
    pub pids: Vec<BigUint>,
    pub pfid: Option<BigUint>,
    pub peid: Option<BigUint>,
    pub fid: Option<BigUint>,
    pub eid: Option<BigUint>,
}

/// Full execution result of a `.xd` script.
#[derive(Clone, Debug)]
pub struct RunReport {
    pub env: CompiledEnv,
    pub symbols: Vec<SymbolSummary>,
    pub outputs: Vec<EvalOutput>,
}

fn unwind_global_call(expr: &SurfaceExpr) -> Option<(String, Vec<SurfaceExpr>)> {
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

fn build_blind_runtime(pids: &[BigUint], env: &CompiledEnv, line: usize) -> Result<BlindRuntime, XdError> {
    if pids.is_empty() {
        return Ok(BlindRuntime::from_irs(Vec::new(), Vec::new()));
    }
    let mut irs = Vec::with_capacity(pids.len());
    for pid in pids {
        if let Some(prog) = env.blind_progs.values().find(|p| &p.pid == pid) {
            irs.push(Arc::clone(&prog.ir));
        } else {
            return BlindRuntime::new(pids).map_err(|e| XdError::new(line, e));
        }
    }
    Ok(BlindRuntime::from_irs(pids.to_vec(), irs))
}

fn optimize_with_limb(expr: &Expr, num_pids: usize, opts: RunOptions, stats: &mut DualEngineStats) -> Expr {
    if !opts.enable_limb_opt || expr.nodes.is_empty() {
        return expr.clone();
    }
    match partial_eval_with_limb(expr, num_pids as u64, LIMB_OPT_MAX_STEPS, LIMB_OPT_MAX_NODES) {
        Ok((residual, pstats)) => {
            stats.limb_steps += pstats.limb_steps;
            stats.limb_input_nodes += pstats.input_nodes;
            stats.limb_output_nodes += pstats.output_nodes;
            residual
        }
        Err(_) => expr.clone(),
    }
}

fn has_free_var(term: &BTerm, depth: u32) -> bool {
    match term {
        BTerm::Var(i) => *i >= depth,
        BTerm::Lam(b) => has_free_var(b, depth + 1),
        BTerm::App(l, r) => has_free_var(l, depth) || has_free_var(r, depth),
        _ => false,
    }
}

fn extract_church_tuple_nats(term: &BTerm, rt: &mut BlindRuntime, budget: EvalBudget) -> Option<Vec<BigUint>> {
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
    let mut out = Vec::with_capacity(args.len());
    for arg in args {
        if has_free_var(arg, 0) {
            return None;
        }
        out.push(bterm_as_nat(arg, rt, budget)?);
    }
    Some(out)
}

fn format_bterm(term: &BTerm, pids: &[BigUint]) -> String {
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

fn bterm_to_values(term: &BTerm, rt: &mut BlindRuntime, budget: EvalBudget, steps: usize) -> Vec<EvaluatedValue> {
    if let Some(nat) = bterm_as_nat(term, rt, budget) {
        return vec![EvaluatedValue {
            formatted: format_bterm(term, rt.pids()),
            nat_value: Some(nat),
            steps,
            status: EvalStatus::NormalForm,
        }];
    }
    if let Some(nats) = extract_church_tuple_nats(term, rt, budget) {
        let single = nats.len() == 1;
        return nats
            .into_iter()
            .map(|n| EvaluatedValue {
                formatted: if single { format!("({n})") } else { n.to_string() },
                nat_value: Some(n),
                steps,
                status: EvalStatus::NormalForm,
            })
            .collect();
    }
    vec![EvaluatedValue {
        formatted: format_bterm(term, rt.pids()),
        nat_value: None,
        steps,
        status: EvalStatus::NormalForm,
    }]
}

fn remap_expr_pids(expr: &Expr, old_pids: &[BigUint], pid_map: &HashMap<&BigUint, u64>, shift: u64) -> Expr {
    let old_p = old_pids.len() as u64;
    let nodes = expr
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
        .collect();
    Expr { nodes }
}

fn remap_bterm_pids(term: &BTerm, old_pids: &[BigUint], pid_map: &HashMap<&BigUint, u64>) -> BTerm {
    match term {
        BTerm::Pid(i) => BTerm::Pid(pid_map[&old_pids[*i]] as usize),
        BTerm::Lam(b) => BTerm::lam(remap_bterm_pids(b, old_pids, pid_map)),
        BTerm::App(l, r) => BTerm::app(remap_bterm_pids(l, old_pids, pid_map), remap_bterm_pids(r, old_pids, pid_map)),
        other => other.clone(),
    }
}

fn eval_bridged_general(
    be: &BridgedExpr, env: &CompiledEnv, opts: RunOptions, line: usize,
) -> Result<(Vec<EvaluatedValue>, DualEngineStats), XdError> {
    let mut stats = DualEngineStats::default();
    let residual = optimize_with_limb(&be.expr, be.pids.len(), opts, &mut stats);
    let mut rt = build_blind_runtime(&be.pids, env, line)?;
    let term = eval_bridged_with_runtime(&residual, &mut rt, opts.budget).map_err(|e| XdError::new(line, e))?;
    let steps = usize::try_from(stats.limb_steps + rt.stats.blind_calls).unwrap_or(usize::MAX);
    let values = bterm_to_values(&term, &mut rt, opts.budget, steps);
    stats.add_blind(&rt.stats);
    Ok((values, stats))
}

fn eval_multi_blind_prog(
    prog: &CompiledBlindProgram, raw_args: &[SurfaceExpr], env: &CompiledEnv, opts: RunOptions, line: usize,
) -> Result<EvalOutput, XdError> {
    let mut stats = DualEngineStats::default();
    let mut initial = vec![BigUint::from(0u32); prog.width];
    for (reg, val) in &prog.constants {
        initial[*reg] = val.clone();
    }
    for (j, arg) in raw_args.iter().enumerate() {
        let ae = compile_closed_expr(arg, env)?;
        let (vals, arg_stats) = eval_bridged_general(&ae, env, opts, line)?;
        stats.add_dual(&arg_stats);
        let nat = vals.first().and_then(|v| v.nat_value.clone()).ok_or_else(|| {
            XdError::new(line, format!("argument {j} to Blind program '{}' did not evaluate to a Nat", prog.name))
        })?;
        initial[prog.params[j]] = nat;
    }
    let mut rt = BlindRuntime::from_irs(vec![prog.pid.clone()], vec![Arc::clone(&prog.ir)]);
    let final_regs = rt.step_n(0, &initial, &BigUint::from(1u32)).map_err(|e| XdError::new(line, e))?;
    stats.add_blind(&rt.stats);
    let values = prog
        .outputs
        .iter()
        .map(|&reg| {
            let val = final_regs[reg].clone();
            EvaluatedValue { formatted: val.to_string(), nat_value: Some(val), steps: 1, status: EvalStatus::NormalForm }
        })
        .collect();
    Ok(EvalOutput { values, stats })
}

fn eval_multi_pimp_func(
    bf: &BridgedFunc, raw_args: &[SurfaceExpr], env: &CompiledEnv, opts: RunOptions, line: usize,
) -> Result<EvalOutput, XdError> {
    let mut stats = DualEngineStats::default();
    let mut compiled_args = Vec::with_capacity(raw_args.len());
    let mut pid_set: BTreeSet<BigUint> = bf.pids.iter().cloned().collect();
    for arg in raw_args {
        let ae = compile_closed_expr(arg, env)?;
        pid_set.extend(ae.pids.iter().cloned());
        compiled_args.push(ae);
    }
    let merged_pids: Vec<BigUint> = pid_set.into_iter().collect();
    let pid_map: HashMap<&BigUint, u64> = merged_pids.iter().enumerate().map(|(i, p)| (p, i as u64)).collect();
    let mut rt = build_blind_runtime(&merged_pids, env, line)?;

    let mut arg_terms = Vec::with_capacity(compiled_args.len());
    for ae in &compiled_args {
        let opt = optimize_with_limb(&ae.expr, ae.pids.len(), opts, &mut stats);
        let raw = BTerm::from_expr(&opt, ae.pids.len()).map_err(|e| XdError::new(line, e))?;
        let term = if ae.pids == merged_pids { raw } else { remap_bterm_pids(&raw, &ae.pids, &pid_map) };
        arg_terms.push(eval_bterm_with_runtime(term, &mut rt, opts.budget).map_err(|e| XdError::new(line, e))?);
    }
    let remapped_bf = if bf.pids == merged_pids {
        bf.clone()
    } else {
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
    let outs = eval_bridged_func_with_runtime(&remapped_bf, &arg_terms, &mut rt, opts.budget)
        .map_err(|e| XdError::new(line, e))?;
    let values = outs
        .iter()
        .map(|term| EvaluatedValue {
            formatted: format_bterm(term, rt.pids()),
            nat_value: bterm_as_nat(term, &mut rt, opts.budget),
            steps: 0,
            status: EvalStatus::NormalForm,
        })
        .collect();
    stats.add_blind(&rt.stats);
    Ok(EvalOutput { values, stats })
}

/// Execute a parsed unified `.xd` script with explicit [`RunOptions`].
pub fn run_script_with_options(script: &Script, opts: RunOptions) -> Result<RunReport, XdError> {
    let (mut env, mut symbols, mut outputs) = (CompiledEnv::default(), Vec::new(), Vec::new());

    for stmt in &script.stmts {
        match stmt {
            Stmt::Import { path, line } => {
                return Err(XdError::new(*line, format!("unresolved import \"{path}\"; use run_script_file")));
            }
            Stmt::ProgramRaw { source, line, .. } => {
                let prog = parse_blind_program(source, *line)?;
                if env.has_symbol(&prog.name) {
                    return Err(XdError::new(*line, format!("duplicate symbol '{}'", prog.name)));
                }
                symbols.push(SymbolSummary {
                    name: prog.name.clone(), kind: SymbolKind::Program, arity: prog.params.len() as u64,
                    assigns: 0, outputs: prog.outputs.len(), pids: vec![prog.pid.clone()],
                    pfid: None, peid: None, fid: None, eid: None,
                });
                env.blind_progs.insert(prog.name.clone(), prog);
            }
            Stmt::Func(def) => {
                if env.has_symbol(&def.name) {
                    return Err(XdError::new(0, format!("duplicate symbol '{}'", def.name)));
                }
                let bf = compile_func_def(def, &env)?;
                let pfid = encode_pfid(&bf).map_err(|e| XdError::new(0, format!("PFID encode error: {e}")))?;
                let peid = lower_bridged_single_output(&bf)
                    .map(|be| encode_peid(&be))
                    .transpose()
                    .map_err(|e| XdError::new(0, format!("PEID encode error: {e}")))?;
                let (fid, eid) = if bf.pids.is_empty() {
                    let fid = encode_fid(&bf.func, 0).map_err(|e| XdError::new(0, format!("FID encode error: {e}")))?;
                    let eid = lower_single_output(&bf.func).map(|e| encode_eid(&e, 0)).transpose()
                        .map_err(|e| XdError::new(0, format!("EID encode error: {e}")))?;
                    (Some(fid), eid)
                } else { (None, None) };
                symbols.push(SymbolSummary {
                    name: def.name.clone(), kind: SymbolKind::Function, arity: bf.func.arity,
                    assigns: bf.func.assigns.len(), outputs: bf.func.returns.len(), pids: bf.pids.clone(),
                    pfid: Some(pfid), peid, fid, eid,
                });
                env.funcs.insert(def.name.clone(), bf);
            }
            Stmt::Global { name, expr, line } => {
                if env.has_symbol(name) {
                    return Err(XdError::new(*line, format!("duplicate symbol '{name}'")));
                }
                let be = compile_closed_expr(expr, &env)?;
                let peid = encode_peid(&be).map_err(|e| XdError::new(*line, format!("PEID encode error: {e}")))?;
                let eid = if be.pids.is_empty() {
                    Some(encode_eid(&be.expr, 0).map_err(|e| XdError::new(*line, format!("EID encode error: {e}")))?)
                } else { None };
                symbols.push(SymbolSummary {
                    name: name.clone(), kind: SymbolKind::Global, arity: 0, assigns: 0, outputs: 1,
                    pids: be.pids.clone(), pfid: None, peid: Some(peid), fid: None, eid,
                });
                env.globals.insert(name.clone(), be);
            }
            Stmt::Eval { expr, line } => {
                if let Some((name, raw_args)) = unwind_global_call(expr) {
                    if let Some(prog) = env.blind_progs.get(&name) {
                        if prog.outputs.len() > 1 && raw_args.len() == prog.params.len() {
                            outputs.push(eval_multi_blind_prog(prog, &raw_args, &env, opts, *line)?);
                            continue;
                        }
                    }
                    if let Some(bf) = env.funcs.get(&name) {
                        if bf.func.returns.len() > 1 && raw_args.len() as u64 == bf.func.arity {
                            outputs.push(eval_multi_pimp_func(bf, &raw_args, &env, opts, *line)?);
                            continue;
                        }
                    }
                }
                let be = compile_closed_expr(expr, &env)?;
                let (values, stats) = eval_bridged_general(&be, &env, opts, *line)?;
                outputs.push(EvalOutput { values, stats });
            }
        }
    }
    Ok(RunReport { env, symbols, outputs })
}

/// Execute a parsed `.xd` script with Limb partial evaluation enabled by default.
pub fn run_script(script: &Script, budget: EvalBudget) -> Result<RunReport, XdError> {
    run_script_with_options(script, RunOptions { budget, enable_limb_opt: true })
}

/// Load a `.xd` script file with sandboxed relative `import`s and execute it.
#[cfg(not(target_arch = "wasm32"))]
pub fn run_script_file(path: &std::path::Path, opts: RunOptions) -> Result<RunReport, XdError> {
    let script = crate::imports::load_script_with_imports(path)?;
    run_script_with_options(&script, opts)
}
