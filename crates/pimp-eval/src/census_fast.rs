//! High-speed census engines: push-sieve + 64k seed `EID`, `O(1)`-peek `FID`/`PEID`, and `PidSlice`.
//!
//! Zero floating-point arithmetic (`0` floats). `wasm32`-clean.

use crate::affine_stream::{
    project_block_u64, resolve_sieved_u64, seed_budget_ok, warm_sieve_table, SeedEntry, SeedKind,
    SieveBuf, StreamOutcome, SEED_LEN, SEED_MIN_COUNT, SIEVE_CHUNK_SIZE,
};
use crate::census::{
    affine_budget_ok, decode_eid_auto, fast_nat_budget_ok, format_nf_eid, next_eid_expr,
    run_chunks_fold, CensusReport, ChunkAcc,
};
use crate::eval::{expr_within_budget, subst_env, EvalBudget, EvalStatus};
use crate::session::{is_mod3_eq2, is_pure_church_readable, EvalSession};
use crate::term::Term;
use num_bigint::BigUint;
use num_traits::ToPrimitive;
use pimp_codec::{
    decode_eid_u64_fast, decode_fid, decode_peid, encode_eid, encode_eid_u64, encode_peid,
    format_bridged_expr, gamma_decode, lower_single_output, peek_fid_u64, peek_peid_eid_u64,
    peek_peid_u64, BridgedExpr, CodecError, Expr, Func, NodeKind, PidSlice,
};
use std::sync::OnceLock;

static SEED_TABLE: OnceLock<Box<[SeedEntry]>> = OnceLock::new();

fn get_seed_table() -> &'static [SeedEntry] {
    SEED_TABLE.get_or_init(build_seed_table)
}

fn eval_and_classify_normal(
    session: &mut EvalSession,
    expr: &Expr,
    ctx: u64,
    budget: EvalBudget,
    escalate: bool,
) -> (crate::session::SessionEvalResult, bool, bool) {
    let (mut res, mut dag_root) = session.eval_expr_with_root(expr, ctx, budget);
    if escalate
        && ctx == 0
        && matches!(res.status, EvalStatus::StepLimit | EvalStatus::NodeLimit | EvalStatus::ExpandLimit)
    {
        res = session.prove_open_result(expr, res, budget);
        dag_root = None;
    }
    if res.status != EvalStatus::NormalForm {
        return (res, false, false);
    }
    let direct_nat = res.sym_nat.is_some();
    let church = direct_nat
        || res.symbol.as_ref().is_some_and(|s| s.is_church())
        || dag_root.is_some_and(|root| {
            let maybe_lam = res.expr.as_ref().is_none_or(|nf| nf.nodes.first().is_some_and(|n| n.k > 0));
            maybe_lam && session.dag_mut().eval_id_as_sym_nat(root).is_some()
        })
        || res.expr.as_ref().is_some_and(|nf| is_pure_church_readable(nf, ctx));
    (res, direct_nat, church)
}

fn build_seed_table() -> Box<[SeedEntry]> {
    let budget = EvalBudget::default();
    warm_sieve_table();
    let mut out = vec![
        SeedEntry { val: 0, steps: 0, kind: SeedKind::Fallback, flags: 0, _pad: 0 };
        SEED_LEN
    ];
    let mut session = EvalSession::new(budget);
    let mut sbuf = SieveBuf::default();
    for chunk_lo in (0..SEED_LEN).step_by(SIEVE_CHUNK_SIZE) {
        let len = SIEVE_CHUNK_SIZE.min(SEED_LEN - chunk_lo);
        project_block_u64(chunk_lo as u64, len, &mut sbuf);
        for i in 0..len {
            let eid = (chunk_lo + i) as u64;
            let entry = match resolve_sieved_u64(eid, sbuf.meta[i], sbuf.vals[i], budget, Some(&out[..chunk_lo + i])) {
                StreamOutcome::DirectNat { nf_eid } => {
                    SeedEntry { val: nf_eid, steps: 0, kind: SeedKind::NormalU64, flags: 3, _pad: 0 }
                }
                StreamOutcome::NormalU64 { nf_eid, steps, church_readable } => {
                    let dn = nf_eid % 3 == 2;
                    let flags = u8::from(dn) | (u8::from(church_readable || dn) << 1);
                    SeedEntry { val: nf_eid, steps: u32::try_from(steps).unwrap_or(u32::MAX), kind: SeedKind::NormalU64, flags, _pad: 0 }
                }
                StreamOutcome::SeedNormalNoU64 { steps, direct_nat, church_readable } => SeedEntry {
                    val: 0, steps: u32::try_from(steps).unwrap_or(u32::MAX), kind: SeedKind::NormalNoU64,
                    flags: u8::from(direct_nat) | (u8::from(church_readable) << 1), _pad: 0,
                },
                StreamOutcome::Cycle { steps } => {
                    SeedEntry { val: 0, steps: u32::try_from(steps).unwrap_or(u32::MAX), kind: SeedKind::Cycle, flags: 0, _pad: 0 }
                }
                StreamOutcome::NonTerminating { steps } => {
                    SeedEntry { val: 0, steps: u32::try_from(steps).unwrap_or(u32::MAX), kind: SeedKind::NonTerminating, flags: 0, _pad: 0 }
                }
                StreamOutcome::Fallback { target_eid, steps: extra } => {
                    let Ok(expr) = decode_eid_u64_fast(target_eid, 0) else { continue };
                    let rem = EvalBudget { max_steps: budget.max_steps.saturating_sub(extra), ..budget };
                    let (res, direct_nat, church) = eval_and_classify_normal(&mut session, &expr, 0, rem, true);
                    let tot = u32::try_from(res.steps.saturating_add(extra)).unwrap_or(u32::MAX);
                    match res.status {
                        EvalStatus::Cycle => SeedEntry { val: 0, steps: tot, kind: SeedKind::Cycle, flags: 0, _pad: 0 },
                        EvalStatus::NonTerminating => SeedEntry { val: 0, steps: tot, kind: SeedKind::NonTerminating, flags: 0, _pad: 0 },
                        EvalStatus::NormalForm => {
                            let flags = u8::from(direct_nat) | (u8::from(church) << 1);
                            if let Some(nf) = res.expr.as_ref() {
                                if let Some(nf_u64) = encode_eid_u64(nf, 0) {
                                    SeedEntry { val: nf_u64, steps: tot, kind: SeedKind::NormalU64, flags, _pad: 0 }
                                } else {
                                    SeedEntry { val: 0, steps: tot, kind: SeedKind::Fallback, flags: 0, _pad: 0 }
                                }
                            } else {
                                SeedEntry { val: 0, steps: tot, kind: SeedKind::NormalNoU64, flags, _pad: 0 }
                            }
                        }
                        _ => SeedEntry { val: 0, steps: tot, kind: SeedKind::Fallback, flags: 0, _pad: 0 },
                    }
                }
            };
            out[chunk_lo + i] = entry;
        }
    }
    out.into_boxed_slice()
}

#[allow(clippy::too_many_arguments)]
fn record_eid_session_u64<const TRACK_CLASSES: bool, const ESCALATE: bool>(
    acc: &mut ChunkAcc, session: &mut EvalSession, expr: &Expr, ctx: u64,
    budget: EvalBudget, extra_steps: usize, src_u64: u64,
) {
    let (res, direct_nat, church) = eval_and_classify_normal(session, expr, ctx, budget, ESCALATE);
    if res.status != EvalStatus::NormalForm { acc.record_limit(res.status); return; }
    acc.normal_forms += 1;
    acc.max_steps_seen = acc.max_steps_seen.max(res.steps.saturating_add(extra_steps));
    if direct_nat { acc.direct_nat_nf += 1; }
    if church { acc.church_nat_readable += 1; }
    if TRACK_CLASSES {
        if let Some(nf) = res.expr.as_ref() {
            if let Some(nf_u64) = encode_eid_u64(nf, ctx) {
                acc.add_class_u64(nf_u64, 1, src_u64);
            } else if let Ok(nf_big) = encode_eid(nf, ctx) {
                acc.add_class(nf_big, 1, BigUint::from(src_u64));
            }
        }
    }
}

fn record_eid_session_big<const TRACK_CLASSES: bool, const ESCALATE: bool, F: FnOnce(&Expr) -> Option<BigUint>>(
    acc: &mut ChunkAcc, session: &mut EvalSession, expr: &Expr, ctx: u64,
    budget: EvalBudget, src_id: BigUint, encode_nf: F,
) {
    let (res, direct_nat, church) = eval_and_classify_normal(session, expr, ctx, budget, ESCALATE);
    if res.status != EvalStatus::NormalForm { acc.record_limit(res.status); return; }
    acc.normal_forms += 1;
    acc.max_steps_seen = acc.max_steps_seen.max(res.steps);
    if direct_nat { acc.direct_nat_nf += 1; }
    if church { acc.church_nat_readable += 1; }
    if TRACK_CLASSES {
        if let Some(nf_id) = res.expr.as_ref().and_then(encode_nf) {
            acc.add_class(nf_id, 1, src_id);
        }
    }
}

pub(crate) fn census_eids_acc<const TRACK_CLASSES: bool, const ESCALATE: bool>(
    start: &BigUint, count: u64, context: u64, budget: EvalBudget,
) -> ChunkAcc {
    let fast_nat_ok = context == 0 && fast_nat_budget_ok(budget);
    let affine_ok = context == 0 && affine_budget_ok(budget);
    let base_u64 = start.to_u64().filter(|&s| s.checked_add(count.saturating_sub(1)).is_some());
    let seed = if affine_ok && base_u64.is_some() {
        warm_sieve_table();
        (count >= SEED_MIN_COUNT && seed_budget_ok(budget)).then(get_seed_table)
    } else {
        None
    };

    run_chunks_fold(count, || (EvalSession::new(budget), SieveBuf::default()), |acc, (session, sbuf), lo, hi| {
        if let (true, Some(base)) = (affine_ok, base_u64) {
            let (base_lo, len) = (base + lo, (hi - lo) as usize);
            project_block_u64(base_lo, len, sbuf);
            for i in 0..len {
                let eid_u64 = base_lo + i as u64;
                match resolve_sieved_u64(eid_u64, sbuf.meta[i], sbuf.vals[i], budget, seed) {
                    StreamOutcome::DirectNat { nf_eid } => acc.record_fast_nat_u64_opt::<TRACK_CLASSES>(nf_eid),
                    StreamOutcome::NormalU64 { nf_eid, steps, church_readable } => {
                        acc.record_affine_normal_opt::<TRACK_CLASSES>(nf_eid, eid_u64, steps, church_readable);
                    }
                    StreamOutcome::SeedNormalNoU64 { steps, direct_nat, church_readable } => {
                        acc.normal_forms += 1;
                        acc.max_steps_seen = acc.max_steps_seen.max(steps);
                        if direct_nat { acc.direct_nat_nf += 1; }
                        if church_readable { acc.church_nat_readable += 1; }
                    }
                    StreamOutcome::Cycle { .. } => acc.cycles += 1,
                    StreamOutcome::NonTerminating { .. } => { acc.cycles += 1; acc.non_terminating += 1; }
                    StreamOutcome::Fallback { target_eid, steps: extra } => {
                        let Ok(expr) = decode_eid_u64_fast(target_eid, 0) else { continue };
                        let rem = EvalBudget { max_steps: budget.max_steps.saturating_sub(extra), ..budget };
                        record_eid_session_u64::<TRACK_CLASSES, ESCALATE>(acc, session, &expr, 0, rem, extra, eid_u64);
                    }
                }
            }
        } else if let Some(base) = base_u64 {
            for offset in lo..hi {
                let eid_u64 = base + offset;
                if fast_nat_ok && eid_u64 % 3 == 2 {
                    acc.record_fast_nat_u64_opt::<TRACK_CLASSES>(eid_u64);
                    continue;
                }
                if context > 0 && eid_u64 < context && budget.max_nodes >= 1 {
                    acc.normal_forms += 1;
                    if TRACK_CLASSES { acc.add_class_u64(eid_u64, 1, eid_u64); }
                    continue;
                }
                let Ok(expr) = decode_eid_u64_fast(eid_u64, context) else { continue };
                record_eid_session_u64::<TRACK_CLASSES, ESCALATE>(acc, session, &expr, context, budget, 0, eid_u64);
            }
        } else {
            for offset in lo..hi {
                let Some((expr, eid_big)) = next_eid_expr::<TRACK_CLASSES>(start, None, offset, context, fast_nat_ok, acc) else { continue };
                record_eid_session_big::<TRACK_CLASSES, ESCALATE, _>(acc, session, &expr, context, budget, eid_big, |e| encode_eid(e, context).ok());
            }
        }
    })
}

pub(crate) fn census_eids_inner<const TRACK_CLASSES: bool, const ESCALATE: bool>(
    start: &BigUint, count: u64, context: u64, budget: EvalBudget,
) -> CensusReport {
    let acc = census_eids_acc::<TRACK_CLASSES, ESCALATE>(start, count, context, budget);
    if TRACK_CLASSES {
        acc.finalize(start.clone(), count, |nf| format_nf_eid(nf, context))
    } else {
        acc.finalize_summary(start.clone(), count)
    }
}

// ============================================================================
// FID census with O(1) peek_fid_u64 fast lanes (no OOM on 2^r - 1)
// ============================================================================

fn mark_live_assigns(e: &Expr, base: u64, live: &mut [bool]) {
    for n in &e.nodes {
        if let NodeKind::Var(v) = n.kind {
            if let Some(slot) = v.checked_sub(base).and_then(|d| usize::try_from(d).ok()).and_then(|i| live.get_mut(i)) {
                *slot = true;
            }
        }
    }
}

enum MultiFidStop { Cycle, Limit(EvalStatus) }

fn eval_bound(
    session: &mut EvalSession, expr: &Expr, base: u64, env: &[Term], budget: EvalBudget, need_term: bool,
) -> Result<(Option<Term>, usize), MultiFidStop> {
    let depth = base.checked_add(env.len() as u64).ok_or(MultiFidStop::Limit(EvalStatus::NodeLimit))?;
    if !expr_within_budget(expr, &budget) { return Err(MultiFidStop::Limit(EvalStatus::NodeLimit)); }
    let bound_expr = subst_env(&Term::from_expr(expr, depth), env).to_expr(base).ok_or(MultiFidStop::Limit(EvalStatus::NodeLimit))?;
    let res = session.eval_expr_fast(&bound_expr, base, budget);
    if res.is_cycle || res.status == EvalStatus::Cycle { return Err(MultiFidStop::Cycle); }
    if res.status != EvalStatus::NormalForm { return Err(MultiFidStop::Limit(res.status)); }
    if !need_term { return Ok((None, res.steps)); }
    Ok((Some(Term::from_expr(&res.expr.ok_or(MultiFidStop::Limit(EvalStatus::ExpandLimit))?, base)), res.steps))
}

fn eval_multi_output_fid(session: &mut EvalSession, func: &Func, context: u64, budget: EvalBudget) -> Result<usize, MultiFidStop> {
    let base = context.checked_add(func.arity).filter(|_| func.arity <= budget.max_depth as u64).ok_or(MultiFidStop::Limit(EvalStatus::NodeLimit))?;
    let (s, mut live) = (func.assigns.len(), vec![false; func.assigns.len()]);
    for ret in &func.returns { mark_live_assigns(ret, base, &mut live); }
    for i in (0..s).rev() { if live[i] { mark_live_assigns(&func.assigns[i], base, &mut live); } }
    let (mut env, mut total_steps) = (Vec::with_capacity(s), 0usize);
    for (i, assign) in func.assigns.iter().enumerate() {
        if !live[i] { env.push(Term::identity()); continue; }
        let (val, steps) = eval_bound(session, assign, base, &env, budget, true)?;
        total_steps = total_steps.saturating_add(steps);
        env.push(val.unwrap_or_else(Term::identity));
    }
    for ret in &func.returns { total_steps = total_steps.saturating_add(eval_bound(session, ret, base, &env, budget, false)?.1); }
    Ok(total_steps)
}

fn fid_header_exceeds_budget(arity: u64, assigns: u64, returns: u64, budget: EvalBudget) -> bool {
    let max_n = budget.max_nodes as u64;
    if returns == 1 {
        assigns > 0 && assigns.saturating_mul(2).saturating_add(1) > max_n
    } else {
        arity > budget.max_depth as u64 || assigns > max_n || returns > max_n
    }
}

pub(crate) fn census_fids_inner(start: &BigUint, count: u64, context: u64, budget: EvalBudget) -> CensusReport {
    let base_u64 = start.to_u64().filter(|&s| s.checked_add(count.saturating_sub(1)).is_some());
    let acc = run_chunks_fold(count, || EvalSession::new(budget), |acc, session, lo, hi| {
        for offset in lo..hi {
            if let Some(fid_u64) = base_u64.map(|b| b + offset) {
                let hdr = peek_fid_u64(fid_u64);
                if hdr.returns == 1 && hdr.assigns == 0 {
                    let Some(depth) = context.checked_add(hdr.arity) else { acc.node_limits += 1; continue };
                    let Ok(mut expr) = decode_eid_u64_fast(hdr.body_cursor, depth) else { acc.node_limits += 1; continue };
                    if expr.nodes.is_empty() { acc.node_limits += 1; continue; }
                    let Some(k) = expr.nodes[0].k.checked_add(hdr.arity) else { acc.node_limits += 1; continue };
                    expr.nodes[0].k = k;
                    record_eid_session_u64::<true, true>(acc, session, &expr, context, budget, 0, fid_u64);
                    continue;
                }
                if fid_header_exceeds_budget(hdr.arity, hdr.assigns, hdr.returns, budget) {
                    acc.node_limits += 1;
                    continue;
                }
            }
            let fid = base_u64.map_or_else(|| start + BigUint::from(offset), |b| BigUint::from(b + offset));
            if base_u64.is_none() {
                let (k_b, n1) = gamma_decode(&fid);
                let (s_b, n2) = gamma_decode(&n1);
                let (m1_b, _) = gamma_decode(&n2);
                let (arity, assigns, returns) = (
                    k_b.to_u64().unwrap_or(u64::MAX), s_b.to_u64().unwrap_or(u64::MAX),
                    m1_b.to_u64().map_or(u64::MAX, |m| m.saturating_add(1)),
                );
                if fid_header_exceeds_budget(arity, assigns, returns, budget) { acc.node_limits += 1; continue; }
            }
            let Ok(func) = decode_fid(&fid, context) else { continue };
            if func.returns.len() == 1 {
                if let Some(expr) = lower_single_output(&func) {
                    record_eid_session_big::<true, false, _>(acc, session, &expr, context, budget, fid, |e| encode_eid(e, context).ok());
                } else { acc.node_limits += 1; }
            } else {
                match eval_multi_output_fid(session, &func, context, budget) {
                    Ok(steps) => { acc.normal_forms += 1; acc.max_steps_seen = acc.max_steps_seen.max(steps); }
                    Err(MultiFidStop::Cycle) => acc.cycles += 1,
                    Err(MultiFidStop::Limit(status)) => acc.record_limit(status),
                }
            }
        }
    });
    acc.finalize(start.clone(), count, |nf| format_nf_eid(nf, context))
}

// ============================================================================
// PEID census with O(1) peek_peid_eid_u64 fast lanes & PidSlice census
// ============================================================================

fn format_peid_safe(nf: &BigUint) -> String {
    let num_pids = nf.to_u64().map_or_else(
        || gamma_decode(nf).0.to_u64().unwrap_or(u64::MAX),
        |u| peek_peid_u64(u).num_pids,
    );
    if num_pids > 1_024 {
        format!("[{num_pids} PIDs] P0")
    } else {
        decode_peid(nf).map_or_else(|_| nf.to_string(), |be| format_bridged_expr(&be))
    }
}

pub(crate) fn census_peids_inner(start: &BigUint, count: u64, budget: EvalBudget) -> CensusReport {
    let fast_nat_ok = fast_nat_budget_ok(budget);
    let base_u64 = start.to_u64().filter(|&s| s.checked_add(count.saturating_sub(1)).is_some());
    let acc = run_chunks_fold(count, || EvalSession::new(budget), |acc, session, lo, hi| {
        for offset in lo..hi {
            if let Some(peid_u64) = base_u64.map(|b| b + offset) {
                if peid_u64 & 1 == 0 {
                    let eid = peid_u64 >> 1;
                    if fast_nat_ok && eid % 3 == 2 { acc.record_fast_nat_u64_opt::<true>(peid_u64); continue; }
                    let Ok(expr) = decode_eid_u64_fast(eid, 0) else { continue };
                    let (res, dn, ch) = eval_and_classify_normal(session, &expr, 0, budget, false);
                    if res.status != EvalStatus::NormalForm { acc.record_limit(res.status); continue; }
                    acc.normal_forms += 1;
                    acc.max_steps_seen = acc.max_steps_seen.max(res.steps);
                    if dn { acc.direct_nat_nf += 1; }
                    if ch { acc.church_nat_readable += 1; }
                    if let Some(nf) = res.expr.as_ref() {
                        if let Some(nf_u) = encode_eid_u64(nf, 0).filter(|&v| v <= (u64::MAX >> 1)) {
                            acc.add_class_u64(nf_u << 1, 1, peid_u64);
                        } else if let Ok(nf_b) = encode_eid(nf, 0) {
                            acc.add_class(nf_b << 1, 1, BigUint::from(peid_u64));
                        }
                    }
                    continue;
                }
                if let Some((num_pids, eid_cursor)) = peek_peid_eid_u64(peid_u64) {
                    if num_pids >= 65 || eid_cursor < num_pids {
                        if budget.max_nodes == 0 { acc.node_limits += 1; }
                        else { acc.normal_forms += 1; acc.add_class_u64(peid_u64, 1, peid_u64); }
                        continue;
                    }
                    let Ok(expr) = decode_eid_u64_fast(eid_cursor, num_pids) else { continue };
                    let (res, dn, ch) = eval_and_classify_normal(session, &expr, num_pids, budget, false);
                    if res.status != EvalStatus::NormalForm { acc.record_limit(res.status); continue; }
                    acc.normal_forms += 1;
                    acc.max_steps_seen = acc.max_steps_seen.max(res.steps);
                    if dn { acc.direct_nat_nf += 1; }
                    if ch { acc.church_nat_readable += 1; }
                    if let Some(nf) = res.expr.as_ref() {
                        if encode_eid_u64(nf, num_pids) == Some(eid_cursor) {
                            acc.add_class_u64(peid_u64, 1, peid_u64);
                        } else if let Ok(BridgedExpr { pids, .. }) = decode_peid(&BigUint::from(peid_u64)) {
                            if let Ok(nf_peid) = encode_peid(&BridgedExpr { pids, expr: nf.clone() }) {
                                acc.add_class(nf_peid, 1, BigUint::from(peid_u64));
                            }
                        }
                    }
                    continue;
                }
            }
            let peid = start + BigUint::from(offset);
            if !peid.bit(0) {
                let eid = &peid >> 1;
                if fast_nat_ok && is_mod3_eq2(&eid) { acc.record_fast_nat::<true>(peid); continue; }
                let Ok(expr) = decode_eid_auto(&eid, 0) else { continue };
                record_eid_session_big::<true, false, _>(acc, session, &expr, 0, budget, peid, |e| encode_eid(e, 0).ok().map(|n| n << 1));
            } else {
                let (num_pids_b, _) = gamma_decode(&peid);
                if num_pids_b.to_u64().is_none_or(|p| p > peid.bits()) {
                    if budget.max_nodes == 0 { acc.node_limits += 1; }
                    else { acc.normal_forms += 1; acc.add_class(peid.clone(), 1, peid); }
                    continue;
                }
                let Ok(BridgedExpr { pids, expr }) = decode_peid(&peid) else { continue };
                let ctx = pids.len() as u64;
                record_eid_session_big::<true, false, _>(acc, session, &expr, ctx, budget, peid, |nf| encode_peid(&BridgedExpr { pids, expr: nf.clone() }).ok());
            }
        }
    });
    acc.finalize(start.clone(), count, format_peid_safe)
}

pub(crate) fn census_peid_slice_inner(
    pids: &[BigUint], start_eid: &BigUint, count: u64, budget: EvalBudget,
) -> Result<CensusReport, CodecError> {
    let slice = PidSlice::new(pids.to_vec())?;
    let ctx = slice.context();
    let acc = census_eids_acc::<true, true>(start_eid, count, ctx, budget);
    Ok(acc.finalize_mapped(
        start_eid.clone(),
        count,
        |local_id| slice.peid_of_eid(local_id),
        |local_nf| {
            if slice.pids().len() > 1_024 {
                format!("[{} PIDs] EID({})", slice.pids().len(), local_nf)
            } else {
                decode_eid_auto(local_nf, ctx).map_or_else(
                    |_| slice.peid_of_eid(local_nf).to_string(),
                    |expr| format_bridged_expr(&BridgedExpr { pids: slice.pids().to_vec(), expr }),
                )
            }
        },
    ))
}
