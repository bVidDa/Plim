//! Stateful NDJSON RPC server (`pimp-rpc-1`).
//! Keeps one warm [`pimp_xd::XdSession`] (`EvalSession` + persistent `Blind::Pool`). Zero floats.

use crate::cmd_prove::{golf_report_json, parse_metric, prove_report_json};
use crate::json::{parse_json, to_json_string, JsonValue};
use crate::rpc_format::{
    blind_stats_json, census_report_json, census_slice_report_json, compile_pid_to_limb_with,
    eval_eid_json, j_bigs, j_obj, j_opt_big, j_opt_str, j_opt_u64, j_str, j_u64, j_usize,
    pid_limb_info_json, run_report_json, status_name,
};
use limb_codec::{Limits as LimbLimits, Rank as LimbRank, Status as LimbStatus};
use num_bigint::BigUint;
use pimp_codec::{
    decode_eid, decode_fid, decode_peid, decode_pfid, eid_to_lid, format_bridged_expr,
    format_bridged_func, format_expr, format_expr_js, format_func, format_func_js, lid_to_eid,
    limb_nodes_to_pimp, peid_to_lid_with, pfid_to_lid_with, BridgedExpr, NatToLimb,
    PidCompileOpts, PidSlice, EID_FORMAT_ID, FID_FORMAT_ID, PEID_FORMAT_ID, PFID_FORMAT_ID,
};
use pimp_eval::{
    bterm_as_nat, bterm_as_nat_with_pool, bterm_to_expr, census_eids, census_eids_summary,
    census_fids, census_peid_slice, census_peids, eval_bridged_with_pool,
    eval_bterm_status_with_runtime, eval_lid_symbolic, golf_peid_with_opts, golf_pid_with_opts,
    prove_blind_stop, prove_eid_with, prove_lid_with, BTerm, BlindRuntime, BorrowedBlindRuntime,
    EvalBudget, EvalStatus, GolfConfig, GolfMetric,
};
use pimp_xd::{
    load_script_with_imports, parse_script, CompiledEnv, RunOptions, Script, Stmt, XdSession,
};
use std::io::{self, BufRead, Write};
use std::path::Path;

/// Wire protocol identifier for `pimp rpc`.
pub const PROTOCOL: &str = "pimp-rpc-1";

/// Warm stateful RPC session backed by a single [`XdSession`].
pub struct RpcSession { xd: XdSession }
impl Default for RpcSession { fn default() -> Self { Self::new() } }
impl RpcSession {
    #[must_use]
    pub fn new() -> Self { Self { xd: XdSession::default() } }
    fn reset_script_env(&mut self) { self.xd.env = CompiledEnv::default(); self.xd.fast_plans.clear(); }
}

struct RpcErr { code: &'static str, msg: String }
impl RpcErr {
    fn bad(msg: impl Into<String>) -> Self { Self { code: "invalid_params", msg: msg.into() } }
    fn internal(msg: impl Into<String>) -> Self { Self { code: "internal_error", msg: msg.into() } }
}

fn has_key(p: &JsonValue, k: &str) -> bool { p.get(k).is_some_and(|v| !matches!(v, JsonValue::Null)) }
fn ok_env(id: JsonValue, result: JsonValue) -> String {
    to_json_string(&j_obj(vec![("id", id), ("ok", JsonValue::Bool(true)), ("protocol", j_str(PROTOCOL)), ("result", result)]))
}
fn err_env(id: JsonValue, code: &str, msg: impl Into<String>) -> String {
    to_json_string(&j_obj(vec![
        ("id", id), ("ok", JsonValue::Bool(false)), ("protocol", j_str(PROTOCOL)),
        ("error", j_obj(vec![("code", j_str(code)), ("message", j_str(msg))])),
    ]))
}
fn req_str<'a>(p: &'a JsonValue, k: &str) -> Result<&'a str, RpcErr> {
    p.get(k).and_then(JsonValue::as_str).ok_or_else(|| RpcErr::bad(format!("missing string field '{k}'")))
}
fn req_big(p: &JsonValue, k: &str) -> Result<BigUint, RpcErr> {
    p.get(k).ok_or_else(|| RpcErr::bad(format!("missing integer field '{k}'")))?
        .as_biguint().map_err(|e| RpcErr::bad(format!("field '{k}': {e}")))
}
fn req_big_array(p: &JsonValue, k: &str) -> Result<Vec<BigUint>, RpcErr> {
    let Some(JsonValue::Array(items)) = p.get(k) else {
        return Err(RpcErr::bad(format!("missing array field '{k}'")));
    };
    items.iter().map(|v| v.as_biguint().map_err(|e| RpcErr::bad(format!("field '{k}': {e}")))).collect()
}
fn opt_u64(p: &JsonValue, k: &str, def: u64) -> Result<u64, RpcErr> {
    match p.get(k) { None | Some(JsonValue::Null) => Ok(def), Some(v) => v.as_u64().map_err(|e| RpcErr::bad(format!("field '{k}': {e}"))) }
}
fn opt_u64_alias(p: &JsonValue, primary: &str, alias: &str, def: u64) -> Result<u64, RpcErr> {
    if has_key(p, primary) { opt_u64(p, primary, def) } else { opt_u64(p, alias, def) }
}
fn opt_usize_alias(p: &JsonValue, primary: &str, alias: &str, def: usize) -> Result<usize, RpcErr> {
    let k = if has_key(p, primary) { primary } else { alias };
    usize::try_from(opt_u64_alias(p, primary, alias, def as u64)?).map_err(|_| RpcErr::bad(format!("field '{k}' exceeds usize")))
}
fn opt_bool(p: &JsonValue, k: &str, def: bool) -> Result<bool, RpcErr> {
    match p.get(k) { None | Some(JsonValue::Null) => Ok(def), Some(v) => v.as_bool().ok_or_else(|| RpcErr::bad(format!("field '{k}' must be bool"))) }
}

fn decode_and_format(rank: &LimbRank, ctx: u64) -> Option<String> {
    let mut nodes = Vec::new();
    rank.decode(ctx, &mut nodes)?;
    Some(format_expr(&limb_nodes_to_pimp(&nodes), ctx))
}

fn load_source_or_path(p: &JsonValue) -> Result<Script, RpcErr> {
    if let Some(src) = p.get("source").and_then(JsonValue::as_str) { parse_script(src).map_err(|e| RpcErr::internal(e.to_string())) }
    else if let Some(path) = p.get("path").and_then(JsonValue::as_str) { load_script_with_imports(Path::new(path)).map_err(|e| RpcErr::internal(e.to_string())) }
    else { Err(RpcErr::bad("expected string 'source' or 'path'")) }
}

fn rpc_codec(p: &JsonValue) -> Result<JsonValue, RpcErr> {
    let (op, id, ctx, max_nat) = (req_str(p, "op")?, req_big(p, "id")?, opt_u64(p, "context", 0)?, opt_u64(p, "max_nat", 256)?);
    let fail = |e: pimp_codec::CodecError| RpcErr::internal(e.to_string());
    match op {
        "decode_eid" => {
            let e = decode_eid(&id, ctx).map_err(fail)?;
            Ok(j_obj(vec![("op", j_str(op)), ("id", JsonValue::biguint_str(&id)), ("context", j_u64(ctx)), ("formatted", j_str(format_expr(&e, ctx))), ("js", j_str(format_expr_js(&e, ctx))), ("nodes", j_usize(e.nodes.len()))]))
        }
        "decode_fid" => {
            let f = decode_fid(&id, ctx).map_err(fail)?;
            Ok(j_obj(vec![("op", j_str(op)), ("id", JsonValue::biguint_str(&id)), ("context", j_u64(ctx)), ("arity", j_u64(f.arity)), ("assigns", j_usize(f.assigns.len())), ("outputs", j_usize(f.returns.len())), ("formatted", j_str(format_func(&f, ctx))), ("js", j_str(format_func_js(&f, ctx)))]))
        }
        "decode_peid" => {
            let be = decode_peid(&id).map_err(fail)?;
            Ok(j_obj(vec![("op", j_str(op)), ("id", JsonValue::biguint_str(&id)), ("pids", j_bigs(&be.pids)), ("nodes", j_usize(be.expr.nodes.len())), ("formatted", j_str(format_bridged_expr(&be)))]))
        }
        "decode_pfid" => {
            let bf = decode_pfid(&id).map_err(fail)?;
            Ok(j_obj(vec![("op", j_str(op)), ("id", JsonValue::biguint_str(&id)), ("pids", j_bigs(&bf.pids)), ("arity", j_u64(bf.func.arity)), ("assigns", j_usize(bf.func.assigns.len())), ("outputs", j_usize(bf.func.returns.len())), ("formatted", j_str(format_bridged_func(&bf)))]))
        }
        "eid_to_lid" => {
            let rank = eid_to_lid(&id, ctx, &mut NatToLimb::Unfold { max_nat }).map_err(|e| RpcErr::internal(e.to_string()))?;
            Ok(j_obj(vec![("op", j_str(op)), ("eid", JsonValue::biguint_str(&id)), ("context", j_u64(ctx)), ("lid", JsonValue::biguint_str(&rank.to_biguint()))]))
        }
        "lid_to_eid" => {
            let eid = lid_to_eid(&id.clone().into(), ctx).map_err(|e| RpcErr::internal(e.to_string()))?;
            let expr = decode_eid(&eid, ctx).map_err(fail)?;
            Ok(j_obj(vec![("op", j_str(op)), ("lid", JsonValue::biguint_str(&id)), ("context", j_u64(ctx)), ("eid", JsonValue::biguint_str(&eid)), ("formatted", j_str(format_expr(&expr, ctx)))]))
        }
        _ => Err(RpcErr::bad(format!("unknown codec op '{op}'"))),
    }
}

fn budget_from(p: &JsonValue, def_steps: usize, def_nodes: usize) -> Result<EvalBudget, RpcErr> {
    Ok(EvalBudget {
        max_steps: opt_usize_alias(p, "max_steps", "steps", def_steps)?,
        max_nodes: opt_usize_alias(p, "max_nodes", "nodes", def_nodes)?,
        ..EvalBudget::default()
    })
}

fn rpc_eval(session: &mut RpcSession, p: &JsonValue) -> Result<JsonValue, RpcErr> {
    let (ctx, budget) = (opt_u64(p, "context", 0)?, budget_from(p, 20_000, 8_192)?);
    if has_key(p, "eid") {
        let eid = req_big(p, "eid")?;
        return eval_eid_json(&mut session.xd.eval, &eid, ctx, budget).map_err(RpcErr::internal);
    }
    if has_key(p, "lid") {
        let lid = req_big(p, "lid")?;
        if p.get("mode").and_then(JsonValue::as_str) == Some("symbolic") {
            let sym = eval_lid_symbolic(&lid, opt_usize_alias(p, "max_work", "work", 16_384)?, opt_u64(p, "max_bits", 65_536)?)
                .ok_or_else(|| RpcErr::internal(format!("symbolic analysis failed for LID {lid}")))?;
            return Ok(j_obj(vec![
                ("kind", j_str("lid")), ("mode", j_str("symbolic")), ("lid", JsonValue::biguint_str(&lid)),
                ("is_church", JsonValue::Bool(sym.is_church)), ("label", j_str(sym.label)),
                ("size_rank", j_str(sym.size_rank)),
                ("exact", j_opt_big(sym.value_exact.as_ref())), ("mod_7", j_opt_u64(sym.mod_7)),
                ("mod_1000", j_opt_u64(sym.mod_1000)), ("work", j_usize(sym.work)),
            ]));
        }
        let limits = LimbLimits { context: ctx, steps: budget.max_steps as u64, nodes: budget.max_nodes as u64 };
        let row = session.xd.eval.eval_lid(&LimbRank::from(lid.clone()), limits)
            .ok_or_else(|| RpcErr::internal(format!("failed to decode LID {lid}")))?;
        let (status, is_cycle, nf_lid, fmt) = match row.status {
            LimbStatus::Normal => (
                "NormalForm", false,
                row.rank.as_ref().map(LimbRank::to_biguint),
                row.rank.as_ref().and_then(|r| decode_and_format(r, ctx)),
            ),
            LimbStatus::Cycle => ("Cycle", true, None, None),
            LimbStatus::Steps => ("StepLimit", false, None, None),
            LimbStatus::Nodes => ("NodeLimit", false, None, None),
        };
        return Ok(j_obj(vec![
            ("kind", j_str("lid")), ("mode", j_str("normal")), ("lid", JsonValue::biguint_str(&lid)),
            ("context", j_u64(ctx)), ("status", j_str(status)), ("is_cycle", JsonValue::Bool(is_cycle)),
            ("steps", j_u64(row.steps)), ("normal_lid", j_opt_big(nf_lid.as_ref())), ("formatted", j_opt_str(fmt)),
        ]));
    }
    if has_key(p, "peid") {
        let peid = req_big(p, "peid")?;
        let be = decode_peid(&peid).map_err(|e| RpcErr::internal(e.to_string()))?;
        let (term, status, bstats, nat) = if be.pids.is_empty() || be.pids.iter().all(|pid| session.xd.ir_by_pid.contains_key(pid)) {
            let irs: Vec<_> = be.pids.iter().map(|pid| session.xd.ir_by_pid[pid].clone()).collect();
            let mut rt = BorrowedBlindRuntime::new(&mut session.xd.pool, &be.pids, &irs);
            let (t, st) = eval_bridged_with_pool(&be.expr, &mut rt, budget).map_err(RpcErr::internal)?;
            let n = (st == EvalStatus::NormalForm).then(|| bterm_as_nat_with_pool(&t, &mut rt, budget)).flatten();
            (t, st, rt.stats, n)
        } else {
            let mut rt = BlindRuntime::new(&be.pids).map_err(RpcErr::internal)?;
            let bt = BTerm::from_expr(&be.expr, rt.len()).map_err(RpcErr::internal)?;
            let (t, st) = eval_bterm_status_with_runtime(bt, &mut rt, budget).map_err(RpcErr::internal)?;
            let n = (st == EvalStatus::NormalForm).then(|| bterm_as_nat(&t, &mut rt, budget)).flatten();
            (t, st, rt.stats, n)
        };
        let formatted = match &term {
            BTerm::Nat(n) => n.to_string(),
            _ => bterm_to_expr(&term, be.pids.len()).map_or_else(|| format!("{term:?}"), |expr| format_bridged_expr(&BridgedExpr { pids: be.pids.clone(), expr })),
        };
        return Ok(j_obj(vec![
            ("kind", j_str("peid")), ("peid", JsonValue::biguint_str(&peid)), ("pids", j_bigs(&be.pids)),
            ("status", j_str(status_name(status, false))), ("formatted", j_str(formatted)),
            ("nat", j_opt_big(nat.as_ref())), ("stats", blind_stats_json(&bstats)),
        ]));
    }
    Err(RpcErr::bad("eval requires one of 'eid', 'lid', or 'peid'"))
}

fn rpc_run(session: &mut RpcSession, p: &JsonValue) -> Result<JsonValue, RpcErr> {
    let script = load_source_or_path(p)?;
    let opts = RunOptions { budget: budget_from(p, 20_000, 8_192)?, enable_limb_opt: opt_bool(p, "enable_limb_opt", true)? };
    if !opt_bool(p, "persist", false)? { session.reset_script_env(); }
    let (syms, outs) = session.xd.exec_script(&script, opts).map_err(|e| RpcErr::internal(e.to_string()))?;
    Ok(run_report_json(&syms, &outs))
}

fn rpc_census(p: &JsonValue) -> Result<JsonValue, RpcErr> {
    let (kind, start) = (req_str(p, "kind")?, req_big(p, "start")?);
    let count = p.get("count").ok_or_else(|| RpcErr::bad("missing integer field 'count'"))?.as_u64().map_err(|e| RpcErr::bad(format!("field 'count': {e}")))?;
    let (ctx, budget) = (opt_u64(p, "context", 0)?, budget_from(p, 5_000, EvalBudget::default().max_nodes)?);
    let summary_only = opt_bool(p, "summary_only", false)?;
    match kind {
        "eid" => {
            let rep = if summary_only { census_eids_summary(&start, count, ctx, budget) } else { census_eids(&start, count, ctx, budget) };
            Ok(census_report_json("eid", &rep))
        }
        "fid" => Ok(census_report_json("fid", &census_fids(&start, count, ctx, budget))),
        "peid" => Ok(census_report_json("peid", &census_peids(&start, count, budget))),
        "peid_slice" => {
            let pids = req_big_array(p, "pids")?;
            let slice = PidSlice::new(pids).map_err(|e| RpcErr::bad(format!("field 'pids': {e}")))?;
            let rep = census_peid_slice(slice.pids(), &start, count, budget).map_err(|e| RpcErr::internal(e.to_string()))?;
            Ok(census_slice_report_json(&slice, &rep))
        }
        _ => Err(RpcErr::bad(format!("unknown census kind '{kind}'"))),
    }
}

fn rpc_prove(session: &mut RpcSession, p: &JsonValue) -> Result<JsonValue, RpcErr> {
    if has_key(p, "eid") {
        let (eid, deep) = (req_big(p, "eid")?, opt_bool(p, "deep", false)?);
        let rep = prove_eid_with(session.xd.eval.prover_mut(), &eid, deep).map_err(|e| RpcErr::internal(e.to_string()))?;
        return Ok(prove_report_json("eid", &eid.to_string(), &rep));
    }
    if has_key(p, "lid") {
        let (lid, deep) = (req_big(p, "lid")?, opt_bool(p, "deep", false)?);
        let rep = prove_lid_with(session.xd.eval.prover_mut(), &lid, deep);
        return Ok(prove_report_json("lid", &lid.to_string(), &rep));
    }
    if has_key(p, "pid") {
        let pid = req_big(p, "pid")?;
        let init = req_big_array(p, "init")?;
        let sv = p.get("stop_var").ok_or_else(|| RpcErr::bad("missing integer field 'stop_var'"))?.as_u64().map_err(|e| RpcErr::bad(format!("field 'stop_var': {e}")))?;
        let stop_var = usize::try_from(sv).map_err(|_| RpcErr::bad("field 'stop_var' exceeds usize"))?;
        let horizon = match p.get("horizon") { None | Some(JsonValue::Null) => BigUint::from(1_000_000_000u64), Some(v) => v.as_biguint().map_err(|e| RpcErr::bad(format!("field 'horizon': {e}")))? };
        let rep = prove_blind_stop(&pid, &init, stop_var, &horizon, &mut session.xd.pool).map_err(RpcErr::internal)?;
        return Ok(prove_report_json("pid", &pid.to_string(), &rep));
    }
    Err(RpcErr::bad("prove requires one of 'eid', 'lid', or 'pid'"))
}

fn rpc_compile_pid(session: &mut RpcSession, p: &JsonValue) -> Result<JsonValue, RpcErr> {
    let (max_nat, golf, opt) = (opt_u64(p, "max_nat", 256)?, opt_bool(p, "golf", false)?, opt_bool(p, "opt", false)?);
    let compile_opts = PidCompileOpts { optimize: opt };
    let metric = match p.get("metric") {
        None | Some(JsonValue::Null) => GolfMetric::Nodes,
        Some(v) => parse_metric(v.as_str().ok_or_else(|| RpcErr::bad("field 'metric' must be string"))?).map_err(RpcErr::bad)?,
    };
    let def_cfg = GolfConfig::default();
    let golf_cfg = GolfConfig {
        metric,
        max_steps: opt_usize_alias(p, "max_steps", "steps", def_cfg.max_steps)?,
        max_nodes: opt_usize_alias(p, "max_nodes", "nodes", def_cfg.max_nodes)?,
        enable_au: opt_bool(p, "enable_au", def_cfg.enable_au)?,
        ..def_cfg
    };
    if has_key(p, "pid") {
        let pid = req_big(p, "pid")?;
        if golf {
            let rep = golf_pid_with_opts(&pid, &golf_cfg, compile_opts).map_err(|e| RpcErr::internal(e.to_string()))?.ok_or_else(|| RpcErr::internal(format!("golf returned no result for PID {pid}")))?;
            return Ok(golf_report_json("pid", &pid, &rep));
        }
        let info = compile_pid_to_limb_with(&pid, compile_opts).map_err(RpcErr::internal)?;
        return Ok(pid_limb_info_json(&pid, &info));
    }
    if has_key(p, "peid") {
        let peid = req_big(p, "peid")?;
        let be = decode_peid(&peid).map_err(|e| RpcErr::internal(e.to_string()))?;
        if golf {
            let rep = golf_peid_with_opts(&be, max_nat, &golf_cfg, compile_opts).map_err(|e| RpcErr::internal(e.to_string()))?.ok_or_else(|| RpcErr::internal(format!("golf returned no result for PEID {peid}")))?;
            return Ok(golf_report_json("peid", &peid, &rep));
        }
        let rank = peid_to_lid_with(&be, &mut NatToLimb::Unfold { max_nat }, compile_opts).map_err(|e| RpcErr::internal(e.to_string()))?;
        return Ok(j_obj(vec![("kind", j_str("peid")), ("peid", JsonValue::biguint_str(&peid)), ("lid", JsonValue::biguint_str(&rank.to_biguint()))]));
    }
    if has_key(p, "pfid") {
        let pfid = req_big(p, "pfid")?;
        let bf = decode_pfid(&pfid).map_err(|e| RpcErr::internal(e.to_string()))?;
        let rank = pfid_to_lid_with(&bf, &mut NatToLimb::Unfold { max_nat }, compile_opts).map_err(|e| RpcErr::internal(e.to_string()))?;
        return Ok(j_obj(vec![("kind", j_str("pfid")), ("pfid", JsonValue::biguint_str(&pfid)), ("lid", JsonValue::biguint_str(&rank.to_biguint()))]));
    }
    if p.get("source").is_some() || p.get("path").is_some() {
        let (name, script) = (req_str(p, "name")?, load_source_or_path(p)?);
        let defs = Script { stmts: script.stmts.into_iter().filter(|s| !matches!(s, Stmt::Eval { .. })).collect() };
        let opts = RunOptions { budget: EvalBudget::default(), enable_limb_opt: opt_bool(p, "enable_limb_opt", true)? };
        session.reset_script_env();
        session.xd.exec_script(&defs, opts).map_err(|e| RpcErr::internal(e.to_string()))?;
        if !session.xd.env.has_symbol(name) { return Err(RpcErr { code: "not_found", msg: format!("symbol '{name}' not found") }); }
        let pid = session.xd.compile_function_to_pid(name).map_err(|e| RpcErr::internal(e.to_string()))?;
        return Ok(j_obj(vec![("kind", j_str("xd")), ("name", j_str(name)), ("fusible", JsonValue::Bool(pid.is_some())), ("pid", j_opt_big(pid.as_ref()))]));
    }
    Err(RpcErr::bad("compile_pid requires 'pid', 'peid', 'pfid', or ('source'|'path') + 'name'"))
}

/// Process a single NDJSON RPC request line against `session` and return one compact JSON line.
#[must_use]
pub fn handle_rpc_line(session: &mut RpcSession, line: &str) -> String {
    let req = match parse_json(line) { Ok(v) => v, Err(e) => return err_env(JsonValue::Null, "parse_error", e) };
    if !matches!(req, JsonValue::Object(_)) { return err_env(JsonValue::Null, "invalid_request", "request must be a JSON object"); }
    let id = req.get("id").cloned().unwrap_or(JsonValue::Null);
    let Some(method) = req.get("method").and_then(JsonValue::as_str) else { return err_env(id, "invalid_request", "missing string field 'method'"); };
    let empty = JsonValue::Object(Vec::new());
    let params = match req.get("params") {
        None | Some(JsonValue::Null) => &empty,
        Some(obj @ JsonValue::Object(_)) => obj,
        Some(_) => return err_env(id, "invalid_params", "'params' must be a JSON object"),
    };
    let outcome = match method {
        "ping" => Ok(j_obj(vec![("pong", JsonValue::Bool(true))])),
        "version" => Ok(j_obj(vec![
            ("project", j_str("Pimp-PLIM")), ("repository", j_str("Plim")),
            ("crate_version", j_str(env!("CARGO_PKG_VERSION"))), ("protocol", j_str(PROTOCOL)),
            ("formats", JsonValue::Array(vec![j_str(EID_FORMAT_ID), j_str(FID_FORMAT_ID), j_str(PEID_FORMAT_ID), j_str(PFID_FORMAT_ID)])),
        ])),
        "codec" => rpc_codec(params),
        "eval" => rpc_eval(session, params),
        "run" => rpc_run(session, params),
        "census" => rpc_census(params),
        "compile_pid" => rpc_compile_pid(session, params),
        "prove" => rpc_prove(session, params),
        _ => Err(RpcErr { code: "method_not_found", msg: format!("unknown method '{method}'") }),
    };
    match outcome { Ok(result) => ok_env(id, result), Err(e) => err_env(id, e.code, e.msg) }
}

/// Run the blocking NDJSON `pimp-rpc-1` server loop over stdin/stdout with one warm [`RpcSession`].
pub fn run_rpc_stdio() {
    let (stdin, stdout) = (io::stdin(), io::stdout());
    let mut out = io::BufWriter::new(stdout.lock());
    let mut session = RpcSession::new();
    for line_res in stdin.lock().lines() {
        let Ok(line) = line_res else { break };
        if line.trim().is_empty() { continue; }
        let resp = handle_rpc_line(&mut session, &line);
        if writeln!(out, "{resp}").is_err() || out.flush().is_err() { break; }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn direct_handle_rpc_line_smoke() {
        let mut sess = RpcSession::new();
        let pong = parse_json(&handle_rpc_line(&mut sess, r#"{"id":1,"method":"ping"}"#)).unwrap();
        assert_eq!(pong.get("ok").and_then(JsonValue::as_bool), Some(true));
        assert_eq!(pong.get("result").unwrap().get("pong").and_then(JsonValue::as_bool), Some(true));
        let bad = parse_json(&handle_rpc_line(&mut sess, "{bad")).unwrap();
        assert_eq!(bad.get("ok").and_then(JsonValue::as_bool), Some(false));
        assert_eq!(bad.get("error").unwrap().get("code").and_then(JsonValue::as_str), Some("parse_error"));
    }
}
