//! Shared JSON serializers and compilation formatters for `pimp-cli` and `pimp-rpc-1`.
//! Zero floating-point arithmetic (`0` floats).

use crate::json::JsonValue;
use num_bigint::BigUint;
use pimp_codec::{
    decode_fid, encode_eid, fid_to_limb_nodes, format_expr, limb_nodes_to_pimp,
    pid_to_limb_nodes_with, NatToLimb, PidCompileOpts, PidSlice,
};
use pimp_eval::{BlindStats, CensusReport, EvalBudget, EvalSession, EvalStatus};
use pimp_xd::{EvalOutput, SymbolKind, SymbolSummary};

/// Compiled Limb/BLC metadata for a Blind `PID`.
pub struct PidLimbInfo {
    pub lid: BigUint,
    pub blc: String,
    pub lam: String,
    pub nodes: usize,
    pub width: usize,
}

pub(crate) fn j_obj(pairs: Vec<(&str, JsonValue)>) -> JsonValue {
    JsonValue::Object(pairs.into_iter().map(|(k, v)| (k.to_owned(), v)).collect())
}
pub(crate) fn j_str(s: impl Into<String>) -> JsonValue { JsonValue::Str(s.into()) }
pub(crate) fn j_u64(n: u64) -> JsonValue { JsonValue::Num(n.to_string()) }
pub(crate) fn j_usize(n: usize) -> JsonValue { JsonValue::Num(n.to_string()) }
pub(crate) fn j_opt_u64(v: Option<u64>) -> JsonValue { v.map_or(JsonValue::Null, j_u64) }
pub(crate) fn j_opt_big(v: Option<&BigUint>) -> JsonValue {
    v.map_or(JsonValue::Null, JsonValue::biguint_str)
}
pub(crate) fn j_opt_str(v: Option<String>) -> JsonValue { v.map_or(JsonValue::Null, JsonValue::Str) }
pub(crate) fn j_bigs(vs: &[BigUint]) -> JsonValue {
    JsonValue::Array(vs.iter().map(JsonValue::biguint_str).collect())
}

/// Serialize a [`PidLimbInfo`] into its canonical `pimp-rpc-1` / `--json` representation.
#[must_use]
pub fn pid_limb_info_json(pid: &BigUint, info: &PidLimbInfo) -> JsonValue {
    j_obj(vec![
        ("kind", j_str("pid")),
        ("pid", JsonValue::biguint_str(pid)),
        ("lid", JsonValue::biguint_str(&info.lid)),
        ("blc", j_str(&info.blc)),
        ("lam", j_str(&info.lam)),
        ("nodes", j_usize(info.nodes)),
        ("width", j_usize(info.width)),
    ])
}

/// Compile a Blind `PID` (`>= 1`) into its canonical Limb `LID`, BLC bitstring, and λ-term
/// with explicit [`PidCompileOpts`].
pub fn compile_pid_to_limb_with(pid: &BigUint, opts: PidCompileOpts) -> Result<PidLimbInfo, String> {
    let (limb_nodes, width) = pid_to_limb_nodes_with(pid, opts).map_err(|e| e.to_string())?;
    let lid = limb_codec::encode(&limb_nodes, 0)
        .ok_or_else(|| format!("failed to encode LID for PID {pid}"))?
        .to_biguint();
    let blc = limb_codec::format_blc(&limb_nodes)
        .ok_or_else(|| "failed to format BLC bitstring".to_owned())?;
    let lam = format_expr(&limb_nodes_to_pimp(&limb_nodes), 0);
    Ok(PidLimbInfo { lid, blc, lam, nodes: limb_nodes.len(), width })
}

/// Compile a Pimp `FID` into its canonical closed Limb `LID`.
pub fn fid_to_lid_big(fid: &BigUint, max_nat: u64) -> Result<BigUint, String> {
    let func = decode_fid(fid, 0).map_err(|e| e.to_string())?;
    let limb_nodes = fid_to_limb_nodes(&func, 0, &mut NatToLimb::Unfold { max_nat })
        .map_err(|e| e.to_string())?;
    Ok(limb_codec::encode(&limb_nodes, 0)
        .ok_or_else(|| format!("failed to encode LID for FID {fid}"))?
        .to_biguint())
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
pub fn eval_eid_json(
    eval: &mut EvalSession,
    eid: &BigUint,
    context: u64,
    budget: EvalBudget,
) -> Result<JsonValue, String> {
    let res = eval.eval_eid_fast(eid, context, budget).map_err(|e| e.to_string())?;
    let normal = res.status == EvalStatus::NormalForm && !res.is_cycle;
    let (normal_eid, formatted) = if !normal {
        (None, None)
    } else if let Some(nf) = &res.expr {
        (encode_eid(nf, context).ok(), Some(format_expr(nf, context)))
    } else if let Some(sn) = &res.sym_nat {
        (None, Some(sn.to_string()))
    } else {
        (None, None)
    };
    let nat = normal
        .then(|| {
            res.sym_nat
                .as_ref()
                .and_then(|sn| sn.to_biguint_bounded(budget.max_pow_bits))
                .or_else(|| {
                    res.expr.as_ref().and_then(|nf| {
                        eval.eval_expr_as_sym_nat(nf, context, budget)
                            .and_then(|sn| sn.to_biguint_bounded(budget.max_pow_bits))
                    })
                })
        })
        .flatten();
    Ok(j_obj(vec![
        ("kind", j_str("eid")),
        ("eid", JsonValue::biguint_str(eid)),
        ("context", j_u64(context)),
        ("status", j_str(status_name(res.status, res.is_cycle))),
        ("is_cycle", JsonValue::Bool(res.is_cycle)),
        ("steps", j_usize(res.steps)),
        ("normal_eid", j_opt_big(normal_eid.as_ref())),
        ("formatted", j_opt_str(formatted)),
        ("nat", j_opt_big(nat.as_ref())),
    ]))
}

/// Serialize `.xd` execution symbols and outputs as JSON.
#[must_use]
pub fn run_report_json(symbols: &[SymbolSummary], outputs: &[EvalOutput]) -> JsonValue {
    let syms = symbols
        .iter()
        .map(|s| {
            let kind = match s.kind {
                SymbolKind::Program => "program",
                SymbolKind::Function => "function",
                SymbolKind::Global => "global",
            };
            j_obj(vec![
                ("name", j_str(&s.name)),
                ("kind", j_str(kind)),
                ("arity", j_u64(s.arity)),
                ("assigns", j_usize(s.assigns)),
                ("outputs", j_usize(s.outputs)),
                ("fid", j_opt_big(s.fid.as_ref())),
                ("eid", j_opt_big(s.eid.as_ref())),
                ("pfid", j_opt_big(s.pfid.as_ref())),
                ("peid", j_opt_big(s.peid.as_ref())),
                ("pids", j_bigs(&s.pids)),
            ])
        })
        .collect();
    let outs = outputs
        .iter()
        .map(|o| {
            let vals = o
                .values
                .iter()
                .map(|v| {
                    j_obj(vec![
                        ("formatted", j_str(&v.formatted)),
                        ("nat", j_opt_big(v.nat_value.as_ref())),
                        ("steps", j_usize(v.steps)),
                        ("status", j_str(status_name(v.status, false))),
                    ])
                })
                .collect();
            let st = &o.stats;
            j_obj(vec![
                ("values", JsonValue::Array(vals)),
                (
                    "stats",
                    j_obj(vec![
                        ("fused_blind_hit", JsonValue::Bool(st.fused_blind_hit)),
                        ("limb_steps", j_u64(st.limb_steps)),
                        ("limb_input_nodes", j_usize(st.limb_input_nodes)),
                        ("limb_output_nodes", j_usize(st.limb_output_nodes)),
                        ("blind_calls", j_u64(st.blind_calls)),
                        ("blind_t1_calls", j_u64(st.blind_t1_calls)),
                        ("blind_tn_calls", j_u64(st.blind_tn_calls)),
                        ("total_logical_steps", JsonValue::biguint_str(&st.total_logical_steps)),
                        ("zero_shortcuts", j_u64(st.zero_shortcuts)),
                    ]),
                ),
            ])
        })
        .collect();
    j_obj(vec![("symbols", JsonValue::Array(syms)), ("outputs", JsonValue::Array(outs))])
}

fn census_report_entries(kind: &str, rep: &CensusReport) -> Vec<(&'static str, JsonValue)> {
    let end = &rep.start + BigUint::from(rep.count);
    let top = rep
        .top_classes
        .iter()
        .map(|c| {
            j_obj(vec![
                ("nf_eid", JsonValue::biguint_str(&c.nf_eid)),
                ("count", j_str(c.count.to_string())),
                ("min_eid", JsonValue::biguint_str(&c.min_eid)),
                ("sample_fmt", j_str(&c.sample_fmt)),
            ])
        })
        .collect();
    vec![
        ("kind", j_str(kind)),
        ("start", JsonValue::biguint_str(&rep.start)),
        ("end", JsonValue::biguint_str(&end)),
        ("count", j_str(rep.count.to_string())),
        ("normal_forms", j_str(rep.normal_forms.to_string())),
        ("cycles", j_str(rep.cycles.to_string())),
        ("non_terminating", j_str(rep.non_terminating.to_string())),
        ("step_limits", j_str(rep.step_limits.to_string())),
        ("node_limits", j_str(rep.node_limits.to_string())),
        ("expand_limits", j_str(rep.expand_limits.to_string())),
        ("direct_nat_nf", j_str(rep.direct_nat_nf.to_string())),
        ("church_nat_readable", j_str(rep.church_nat_readable.to_string())),
        ("distinct_nf_eids", j_str(rep.distinct_nf_eids.to_string())),
        ("max_steps_seen", j_str(rep.max_steps_seen.to_string())),
        ("top_classes", JsonValue::Array(top)),
    ]
}

/// Serialize a [`CensusReport`] with exact base-10 string counts, `non_terminating`, and `top_classes`.
#[must_use]
pub fn census_report_json(kind: &str, rep: &CensusReport) -> JsonValue {
    j_obj(census_report_entries(kind, rep))
}

/// Serialize a fixed-PID `peid_slice` [`CensusReport`] with slice geometry metadata.
#[must_use]
pub fn census_slice_report_json(slice: &PidSlice, rep: &CensusReport) -> JsonValue {
    let mut entries = census_report_entries("peid_slice", rep);
    entries.push(("pids", j_bigs(slice.pids())));
    entries.push(("offset", JsonValue::biguint_str(slice.offset())));
    entries.push(("shift", j_u64(slice.shift())));
    entries.push(("stride", JsonValue::biguint_str(&slice.stride())));
    entries.push(("first_peid", JsonValue::biguint_str(&slice.peid_of_eid(&rep.start))));
    j_obj(entries)
}

pub(crate) fn blind_stats_json(s: &BlindStats) -> JsonValue {
    j_obj(vec![
        ("blind_calls", j_u64(s.blind_calls)),
        ("blind_t1_calls", j_u64(s.blind_t1_calls)),
        ("blind_tn_calls", j_u64(s.blind_tn_calls)),
        ("total_logical_steps", JsonValue::biguint_str(&s.total_logical_steps)),
        ("zero_shortcuts", j_u64(s.zero_shortcuts)),
    ])
}
