//! Stateful NDJSON RPC server (`pimp-rpc-1`) and shared JSON formatters for `pimp-cli`.
//! Keeps one warm [`pimp_xd::XdSession`] (`EvalSession` + persistent `Blind::Pool`). Zero floats.

use crate::cmd_prove::{golf_report_json, parse_metric, prove_report_json};
use crate::json::{parse_json, to_json_string, JsonValue};
use limb_codec::{Limits as LimbLimits, Rank as LimbRank, Status as LimbStatus};
use num_bigint::BigUint;
use pimp_codec::{
    decode_eid, decode_fid, decode_peid, decode_pfid, eid_to_lid, encode_eid, fid_to_limb_nodes,
    format_bridged_expr, format_bridged_func, format_expr, format_expr_js, format_func,
    format_func_js, lid_to_eid, limb_nodes_to_pimp, peid_to_lid, pfid_to_lid, pid_to_limb_nodes,
    BridgedExpr, NatToLimb, EID_FORMAT_ID, FID_FORMAT_ID, PEID_FORMAT_ID, PFID_FORMAT_ID,
};
use pimp_eval::{
    bterm_as_nat, bterm_as_nat_with_pool, bterm_to_expr, census_eids, census_fids, census_peids,
    eval_bridged_with_pool, eval_bterm_status_with_runtime, eval_lid_symbolic, golf_peid_with,
    golf_pid_with, prove_blind_stop, prove_eid_with, prove_lid_with, BTerm, BlindRuntime, BlindStats,
    BorrowedBlindRuntime, CensusReport, EvalBudget, EvalSession, EvalStatus, GolfConfig,
    GolfMetric,
};
use pimp_xd::{
    load_script_with_imports, parse_script, CompiledEnv, EvalOutput, RunOptions, Script, Stmt,
    SymbolKind, SymbolSummary, XdSession,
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

/// Compiled Limb/BLC metadata for a Blind `PID`.
pub struct PidLimbInfo { pub lid: BigUint, pub blc: String, pub lam: String, pub nodes: usize, pub width: usize }

struct RpcErr { code: &'static str, msg: String }
impl RpcErr {
    fn bad(msg: impl Into<String>) -> Self { Self { code: "invalid_params", msg: msg.into() } }
    fn internal(msg: impl Into<String>) -> Self { Self { code: "internal_error", msg: msg.into() } }
}

fn j_obj(pairs: Vec<(&str, JsonValue)>) -> JsonValue { JsonValue::Object(pairs.into_iter().map(|(k, v)| (k.to_owned(), v)).collect()) }
fn j_str(s: impl Into<String>) -> JsonValue { JsonValue::Str(s.into()) }
fn j_u64(n: u64) -> JsonValue { JsonValue::Num(n.to_string()) }
fn j_usize(n: usize) -> JsonValue { JsonValue::Num(n.to_string()) }
fn j_opt_u64(v: Option<u64>) -> JsonValue { v.map_or(JsonValue::Null, j_u64) }
fn j_opt_big(v: Option<&BigUint>) -> JsonValue { v.map_or(JsonValue::Null, JsonValue::biguint_str) }
fn j_opt_str(v: Option<String>) -> JsonValue { v.map_or(JsonValue::Null, JsonValue::Str) }
fn j_bigs(vs: &[BigUint]) -> JsonValue { JsonValue::Array(vs.iter().map(JsonValue::biguint_str).collect()) }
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

/// Serialize a [`PidLimbInfo`] into its canonical `pimp-rpc-1` / `--json` representation.
#[must_use]
pub fn pid_limb_info_json(pid: &BigUint, info: &PidLimbInfo) -> JsonValue {
    j_obj(vec![
        ("kind", j_str("pid")), ("pid", JsonValue::biguint_str(pid)), ("lid", JsonValue::biguint_str(&info.lid)),
        ("blc", j_str(&info.blc)), ("lam", j_str(&info.lam)), ("nodes", j_usize(info.nodes)), ("width", j_usize(info.width)),
    ])
}

/// Compile a Blind `PID` (`>= 1`) into its canonical Limb `LID`, BLC bitstring, and λ-term.
pub fn compile_pid_to_limb(pid: &BigUint) -> Result<PidLimbInfo, String> {
    let (limb_nodes, width) = pid_to_limb_nodes(pid).map_err(|e| e.to_string())?;
    let lid = limb_codec::encode(&limb_nodes, 0).ok_or_else(|| format!("failed to encode LID for PID {pid}"))?.to_biguint();
    let blc = limb_codec::format_blc(&limb_nodes).ok_or_else(|| "failed to format BLC bitstring".to_owned())?;
    let lam = format_expr(&limb_nodes_to_pimp(&limb_nodes), 0);
    Ok(PidLimbInfo { lid, blc, lam, nodes: limb_nodes.len(), width })
}

/// Compile a Pimp `FID` into its canonical closed Limb `LID`.
pub fn fid_to_lid_big(fid: &BigUint, max_nat: u64) -> Result<BigUint, String> {
    let func = decode_fid(fid, 0).map_err(|e| e.to_string())?;
    let limb_nodes = fid_to_limb_nodes(&func, 0, &mut NatToLimb::Unfold { max_nat }).map_err(|e| e.to_string())?;
    Ok(limb_codec::encode(&limb_nodes, 0).ok_or_else(|| format!("failed to encode LID for FID {fid}"))?.to_biguint())
}

fn decode_and_format(rank: &LimbRank, ctx: u64) -> Option<String> {
    let mut nodes = Vec::new();
    rank.decode(ctx, &mut nodes)?;
    Some(format_expr(&limb_nodes_to_pimp(&nodes), ctx))
}

/// Canonical string name for an evaluation status.
#[must_use]
pub fn status_name(status: EvalStatus, is_cycle: bool) -> &'static str {
    match status {
        EvalStatus::NormalForm if !is_cycle => "NormalForm",
        EvalStatus::NonTerminating => "NonTerminating",
        EvalStatus::Cycle | EvalStatus::NormalForm => "Cycle",
        _ if is_cycle => "Cycle",
        EvalStatus::StepLimit => "StepLimit",
        EvalStatus::NodeLimit => "NodeLimit",
        EvalStatus::ExpandLimit => "ExpandLimit",
    }
}

/// Evaluate an `EID` via [`EvalSession::eval_eid_fast`] and format as JSON.
pub fn eval_eid_json(eval: &mut EvalSession, eid: &BigUint, context: u64, budget: EvalBudget) -> Result<JsonValue, String> {
    let res = eval.eval_eid_fast(eid, context, budget).map_err(|e| e.to_string())?;
    let normal = res.status == EvalStatus::NormalForm && !res.is_cycle;
    let (normal_eid, formatted) = if !normal { (None, None) }
        else if let Some(nf) = &res.expr { (encode_eid(nf, context).ok(), Some(format_expr(nf, context))) }
        else if let Some(sn) = &res.sym_nat { (None, Some(sn.to_string())) }
        else { (None, None) };
    let nat = normal.then(|| {
        res.sym_nat.as_ref().and_then(|sn| sn.to_biguint_bounded(budget.max_pow_bits)).or_else(|| {
            res.expr.as_ref().and_then(|nf| eval.eval_expr_as_sym_nat(nf, context, budget).and_then(|sn| sn.to_biguint_bounded(budget.max_pow_bits)))
        })
    }).flatten();
    Ok(j_obj(vec![
        ("kind", j_str("eid")), ("eid", JsonValue::biguint_str(eid)), ("context", j_u64(context)),
        ("status", j_str(status_name(res.status, res.is_cycle))), ("is_cycle", JsonValue::Bool(res.is_cycle)),
        ("steps", j_usize(res.steps)), ("normal_eid", j_opt_big(normal_eid.as_ref())),
        ("formatted", j_opt_str(formatted)), ("nat", j_opt_big(nat.as_ref())),
    ]))
}

/// Serialize `.xd` execution symbols and outputs as JSON.
#[must_use]
pub fn run_report_json(symbols: &[SymbolSummary], outputs: &[EvalOutput]) -> JsonValue {
    let syms = symbols.iter().map(|s| {
        let kind = match s.kind { SymbolKind::Program => "program", SymbolKind::Function => "function", SymbolKind::Global => "global" };
        j_obj(vec![
            ("name", j_str(&s.name)), ("kind", j_str(kind)), ("arity", j_u64(s.arity)),
            ("assigns", j_usize(s.assigns)), ("outputs", j_usize(s.outputs)),
            ("fid", j_opt_big(s.fid.as_ref())), ("eid", j_opt_big(s.eid.as_ref())),
            ("pfid", j_opt_big(s.pfid.as_ref())), ("peid", j_opt_big(s.peid.as_ref())), ("pids", j_bigs(&s.pids)),
        ])
    }).collect();
    let outs = outputs.iter().map(|o| {
        let vals = o.values.iter().map(|v| j_obj(vec![
            ("formatted", j_str(&v.formatted)), ("nat", j_opt_big(v.nat_value.as_ref())),
            ("steps", j_usize(v.steps)), ("status", j_str(status_name(v.status, false))),
        ])).collect();
        let st = &o.stats;
        j_obj(vec![
            ("values", JsonValue::Array(vals)),
            ("stats", j_obj(vec![
                ("fused_blind_hit", JsonValue::Bool(st.fused_blind_hit)), ("limb_steps", j_u64(st.limb_steps)),
                ("limb_input_nodes", j_usize(st.limb_input_nodes)), ("limb_output_nodes", j_usize(st.limb_output_nodes)),
                ("blind_calls", j_u64(st.blind_calls)), ("blind_t1_calls", j_u64(st.blind_t1_calls)),
                ("blind_tn_calls", j_u64(st.blind_tn_calls)),
                ("total_logical_steps", JsonValue::biguint_str(&st.total_logical_steps)),
                ("zero_shortcuts", j_u64(st.zero_shortcuts)),
            ])),
        ])
    }).collect();
    j_obj(vec![("symbols", JsonValue::Array(syms)), ("outputs", JsonValue::Array(outs))])
}

/// Serialize a [`CensusReport`] with exact base-10 string counts and `top_classes`.
#[must_use]
pub fn census_report_json(kind: &str, rep: &CensusReport) -> JsonValue {
    let end = &rep.start + BigUint::from(rep.count);
    let top = rep.top_classes.iter().map(|c| j_obj(vec![
        ("nf_eid", JsonValue::biguint_str(&c.nf_eid)), ("count", j_str(c.count.to_string())),
        ("min_eid", JsonValue::biguint_str(&c.min_eid)), ("sample_fmt", j_str(&c.sample_fmt)),
    ])).collect();
    j_obj(vec![
        ("kind", j_str(kind)), ("start", JsonValue::biguint_str(&rep.start)), ("end", JsonValue::biguint_str(&end)),
        ("count", j_str(rep.count.to_string())), ("normal_forms", j_str(rep.normal_forms.to_string())),
        ("cycles", j_str(rep.cycles.to_string())), ("step_limits", j_str(rep.step_limits.to_string())),
        ("node_limits", j_str(rep.node_limits.to_string())), ("expand_limits", j_str(rep.expand_limits.to_string())),
        ("direct_nat_nf", j_str(rep.direct_nat_nf.to_string())),
        ("church_nat_readable", j_str(rep.church_nat_readable.to_string())),
        ("distinct_nf_eids", j_str(rep.distinct_nf_eids.to_string())),
        ("max_steps_seen", j_str(rep.max_steps_seen.to_string())), ("top_classes", JsonValue::Array(top)),
    ])
}

fn blind_stats_json(s: &BlindStats) -> JsonValue {
    j_obj(vec![
        ("blind_calls", j_u64(s.blind_calls)), ("blind_t1_calls", j_u64(s.blind_t1_calls)),
        ("blind_tn_calls", j_u64(s.blind_tn_calls)), ("total_logical_steps", JsonValue::biguint_str(&s.total_logical_steps)),
        ("zero_shortcuts", j_u64(s.zero_shortcuts)),
    ])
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
    let rep = match kind {
        "eid" => census_eids(&start, count, ctx, budget),
        "fid" => census_fids(&start, count, ctx, budget),
        "peid" => census_peids(&start, count, budget),
        _ => return Err(RpcErr::bad(format!("unknown census kind '{kind}'"))),
    };
    Ok(census_report_json(kind, &rep))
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
        let Some(JsonValue::Array(items)) = p.get("init") else { return Err(RpcErr::bad("missing array field 'init'")); };
        let init: Vec<BigUint> = items.iter().map(|v| v.as_biguint().map_err(|e| RpcErr::bad(format!("field 'init': {e}")))).collect::<Result<_, _>>()?;
        let sv = p.get("stop_var").ok_or_else(|| RpcErr::bad("missing integer field 'stop_var'"))?.as_u64().map_err(|e| RpcErr::bad(format!("field 'stop_var': {e}")))?;
        let stop_var = usize::try_from(sv).map_err(|_| RpcErr::bad("field 'stop_var' exceeds usize"))?;
        let horizon = match p.get("horizon") { None | Some(JsonValue::Null) => BigUint::from(1_000_000_000u64), Some(v) => v.as_biguint().map_err(|e| RpcErr::bad(format!("field 'horizon': {e}")))? };
        let rep = prove_blind_stop(&pid, &init, stop_var, &horizon, &mut session.xd.pool).map_err(RpcErr::internal)?;
        return Ok(prove_report_json("pid", &pid.to_string(), &rep));
    }
    Err(RpcErr::bad("prove requires one of 'eid', 'lid', or 'pid'"))
}

fn rpc_compile_pid(session: &mut RpcSession, p: &JsonValue) -> Result<JsonValue, RpcErr> {
    let (max_nat, golf) = (opt_u64(p, "max_nat", 256)?, opt_bool(p, "golf", false)?);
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
            let rep = golf_pid_with(&pid, &golf_cfg).map_err(|e| RpcErr::internal(e.to_string()))?.ok_or_else(|| RpcErr::internal(format!("golf returned no result for PID {pid}")))?;
            return Ok(golf_report_json("pid", &pid, &rep));
        }
        let info = compile_pid_to_limb(&pid).map_err(RpcErr::internal)?;
        return Ok(pid_limb_info_json(&pid, &info));
    }
    if has_key(p, "peid") {
        let peid = req_big(p, "peid")?;
        let be = decode_peid(&peid).map_err(|e| RpcErr::internal(e.to_string()))?;
        if golf {
            let rep = golf_peid_with(&be, max_nat, &golf_cfg).map_err(|e| RpcErr::internal(e.to_string()))?.ok_or_else(|| RpcErr::internal(format!("golf returned no result for PEID {peid}")))?;
            return Ok(golf_report_json("peid", &peid, &rep));
        }
        let rank = peid_to_lid(&be, &mut NatToLimb::Unfold { max_nat }).map_err(|e| RpcErr::internal(e.to_string()))?;
        return Ok(j_obj(vec![("kind", j_str("peid")), ("peid", JsonValue::biguint_str(&peid)), ("lid", JsonValue::biguint_str(&rank.to_biguint()))]));
    }
    if has_key(p, "pfid") {
        let pfid = req_big(p, "pfid")?;
        let bf = decode_pfid(&pfid).map_err(|e| RpcErr::internal(e.to_string()))?;
        let rank = pfid_to_lid(&bf, &mut NatToLimb::Unfold { max_nat }).map_err(|e| RpcErr::internal(e.to_string()))?;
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
