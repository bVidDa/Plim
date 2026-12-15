//! High-throughput exact census engine over `eid-v1`, `fid-v1`, and `peid-v1` ranges.
//!
//! Zero floating-point arithmetic. Parallelized via Rayon on native targets (`wasm32`-clean).

use crate::dag::{DagEngine, DagStatus};
use crate::eval::{
    eval_as_nat, eval_expr, expr_within_budget, normalize, subst_env, EvalBudget, EvalResult,
    EvalStatus,
};
use crate::term::Term;
use num_bigint::BigUint;
use num_traits::ToPrimitive;
use pimp_codec::{
    decode_eid, decode_eid_u64_fast, decode_fid, decode_peid, encode_eid, encode_peid,
    format_bridged_expr, format_expr, lower_single_output, BridgedExpr, CodecError, Expr, Func,
    NodeKind,
};
use std::collections::HashMap;

#[cfg(not(target_arch = "wasm32"))]
const CHUNK_SIZE: u64 = 4_096;
const TOP_K: usize = 10;

/// One equivalence class of input IDs normalizing to the same canonical normal form.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EquivClass {
    pub nf_eid: BigUint,
    pub count: u64,
    pub min_eid: BigUint,
    pub sample_fmt: String,
}

/// Aggregate census report over a contiguous range of `EID`s, `FID`s, or `PEID`s.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CensusReport {
    pub start: BigUint,
    pub count: u64,
    pub normal_forms: u64,
    pub cycles: u64,
    pub step_limits: u64,
    pub node_limits: u64,
    pub expand_limits: u64,
    pub direct_nat_nf: u64,
    pub church_nat_readable: u64,
    pub distinct_nf_eids: usize,
    pub max_steps_seen: usize,
    pub top_classes: Vec<EquivClass>,
}

#[derive(Default)]
struct ChunkAcc {
    normal_forms: u64,
    cycles: u64,
    step_limits: u64,
    node_limits: u64,
    expand_limits: u64,
    direct_nat_nf: u64,
    church_nat_readable: u64,
    max_steps_seen: usize,
    /// `nf_eid -> (count, min_src_id)`
    classes: HashMap<BigUint, (u64, BigUint)>,
}

impl ChunkAcc {
    fn add_class(&mut self, nf_eid: BigUint, count: u64, min_eid: BigUint) {
        self.classes
            .entry(nf_eid)
            .and_modify(|(c, m)| {
                *c += count;
                if min_eid < *m {
                    *m = min_eid.clone();
                }
            })
            .or_insert((count, min_eid));
    }

    fn record_fast_nat(&mut self, id: BigUint) {
        self.normal_forms += 1;
        self.direct_nat_nf += 1;
        self.church_nat_readable += 1;
        self.add_class(id.clone(), 1, id);
    }

    fn record_limit(&mut self, status: EvalStatus) {
        match status {
            EvalStatus::StepLimit => self.step_limits += 1,
            EvalStatus::NodeLimit => self.node_limits += 1,
            EvalStatus::ExpandLimit => self.expand_limits += 1,
            EvalStatus::NormalForm => {}
        }
    }

    #[cfg(not(target_arch = "wasm32"))]
    fn merge(mut self, other: Self) -> Self {
        if other.classes.len() > self.classes.len() {
            return other.merge(self);
        }
        self.normal_forms += other.normal_forms;
        self.cycles += other.cycles;
        self.step_limits += other.step_limits;
        self.node_limits += other.node_limits;
        self.expand_limits += other.expand_limits;
        self.direct_nat_nf += other.direct_nat_nf;
        self.church_nat_readable += other.church_nat_readable;
        self.max_steps_seen = self.max_steps_seen.max(other.max_steps_seen);
        for (nf_eid, (cnt, min_eid)) in other.classes {
            self.add_class(nf_eid, cnt, min_eid);
        }
        self
    }

    fn finalize<F: Fn(&BigUint) -> String>(self, start: BigUint, count: u64, fmt: F) -> CensusReport {
        let distinct_nf_eids = self.classes.len();
        let mut top: Vec<(BigUint, u64, BigUint)> = Vec::with_capacity(TOP_K + 1);
        for (nf_eid, (cnt, min_eid)) in self.classes {
            let take = top.len() < TOP_K || {
                let (lnf, lcnt, _) = &top[TOP_K - 1];
                cnt > *lcnt || (cnt == *lcnt && nf_eid < *lnf)
            };
            if take {
                top.push((nf_eid, cnt, min_eid));
                top.sort_by(|(na, ca, _), (nb, cb, _)| cb.cmp(ca).then_with(|| na.cmp(nb)));
                top.truncate(TOP_K);
            }
        }
        let top_classes = top
            .into_iter()
            .map(|(nf_eid, count, min_eid)| EquivClass { sample_fmt: fmt(&nf_eid), nf_eid, count, min_eid })
            .collect();
        CensusReport {
            start, count, normal_forms: self.normal_forms, cycles: self.cycles,
            step_limits: self.step_limits, node_limits: self.node_limits,
            expand_limits: self.expand_limits, direct_nat_nf: self.direct_nat_nf,
            church_nat_readable: self.church_nat_readable, distinct_nf_eids,
            max_steps_seen: self.max_steps_seen, top_classes,
        }
    }
}

#[cfg(not(target_arch = "wasm32"))]
fn run_chunks<F: Fn(u64, u64) -> ChunkAcc + Sync>(count: u64, eval_chunk: F) -> ChunkAcc {
    use rayon::prelude::*;
    let num_chunks = count.div_ceil(CHUNK_SIZE);
    if num_chunks <= 1 {
        return if count == 0 { ChunkAcc::default() } else { eval_chunk(0, count) };
    }
    (0..num_chunks)
        .into_par_iter()
        .map(|i| eval_chunk(i * CHUNK_SIZE, ((i + 1) * CHUNK_SIZE).min(count)))
        .reduce(ChunkAcc::default, ChunkAcc::merge)
}

#[cfg(target_arch = "wasm32")]
fn run_chunks<F: Fn(u64, u64) -> ChunkAcc>(count: u64, eval_chunk: F) -> ChunkAcc {
    if count == 0 { ChunkAcc::default() } else { eval_chunk(0, count) }
}

#[inline] fn is_mod3_eq2(n: &BigUint) -> bool { n.iter_u32_digits().fold(0u64, |acc, d| (acc + u64::from(d)) % 3) == 2 }
#[inline] fn decode_eid_auto(eid: &BigUint, ctx: u64) -> Result<Expr, CodecError> { eid.to_u64().map_or_else(|| decode_eid(eid, ctx), |n| decode_eid_u64_fast(n, ctx)) }
#[inline] fn encode_nf_eid(term: &Term, ctx: u64) -> Option<BigUint> { term.to_expr(ctx).and_then(|e| encode_eid(&e, ctx).ok()) }
#[inline] fn fast_nat_budget_ok(b: EvalBudget) -> bool { b.max_nodes >= 1 && b.max_depth >= 1 && b.max_steps >= 1 }
fn format_nf_eid(nf_eid: &BigUint, ctx: u64) -> String { decode_eid_auto(nf_eid, ctx).map_or_else(|_| nf_eid.to_string(), |e| format_expr(&e, ctx)) }

fn record_eval<F: FnOnce(&Term) -> Option<BigUint>>(
    acc: &mut ChunkAcc, res: &EvalResult, budget: EvalBudget, src_id: BigUint, encode_nf: F,
) {
    if res.status != EvalStatus::NormalForm { acc.record_limit(res.status); return; }
    acc.normal_forms += 1;
    acc.max_steps_seen = acc.max_steps_seen.max(res.steps);
    if matches!(res.term, Term::Nat(_)) {
        acc.direct_nat_nf += 1;
        acc.church_nat_readable += 1;
    } else if eval_as_nat(&res.term, budget).is_some() {
        acc.church_nat_readable += 1;
    }
    if let Some(nf_id) = encode_nf(&res.term) { acc.add_class(nf_id, 1, src_id); }
}

#[inline]
fn next_eid_expr(
    start: &BigUint, base_u64: Option<u64>, offset: u64, context: u64, fast_nat_ok: bool,
    acc: &mut ChunkAcc,
) -> Option<(Expr, BigUint)> {
    if let Some(eid_u64) = base_u64.map(|b| b + offset) {
        if fast_nat_ok && eid_u64 % 3 == 2 {
            acc.record_fast_nat(BigUint::from(eid_u64));
            return None;
        }
        return decode_eid_u64_fast(eid_u64, context).ok().map(|e| (e, BigUint::from(eid_u64)));
    }
    let eid = start + BigUint::from(offset);
    if fast_nat_ok && is_mod3_eq2(&eid) {
        acc.record_fast_nat(eid);
        return None;
    }
    decode_eid_auto(&eid, context).ok().map(|e| (e, eid))
}

/// Run an exact census over `EID`s `[start, start + count)` with a custom expression evaluator.
#[must_use]
pub fn census_eids_with<F>(
    start: &BigUint, count: u64, context: u64, budget: EvalBudget, eval_fn: F,
) -> CensusReport
where
    F: Fn(&Expr, u64, EvalBudget) -> EvalResult + Sync,
{
    let fast_nat_ok = context == 0 && fast_nat_budget_ok(budget);
    let base_u64 = start.to_u64().filter(|&s| s.checked_add(count.saturating_sub(1)).is_some());
    let acc = run_chunks(count, |lo, hi| {
        let mut acc = ChunkAcc::default();
        for offset in lo..hi {
            let Some((expr, eid_big)) = next_eid_expr(start, base_u64, offset, context, fast_nat_ok, &mut acc) else { continue };
            let res = eval_fn(&expr, context, budget);
            record_eval(&mut acc, &res, budget, eid_big, |t| encode_nf_eid(t, context));
        }
        acc
    });
    acc.finalize(start.clone(), count, |nf| format_nf_eid(nf, context))
}

#[inline]
fn dag_max_work(budget: EvalBudget) -> usize { budget.max_steps.saturating_mul(64).max(4_096) }

fn record_dag_eval<F: FnOnce(Expr) -> Option<BigUint>>(
    acc: &mut ChunkAcc, dag: &mut DagEngine, expr: &Expr, ctx: u64, src_id: BigUint, encode_nf: F,
) {
    dag.reset();
    let res = dag.normalize_expr(expr, ctx);
    match res.status {
        DagStatus::Normal => {
            acc.normal_forms += 1;
            acc.max_steps_seen = acc.max_steps_seen.max(usize::try_from(res.steps).unwrap_or(usize::MAX));
            if res.sym_nat.is_some() {
                acc.direct_nat_nf += 1;
                acc.church_nat_readable += 1;
            } else {
                let readable = match &res.expr {
                    Some(nf) => nf.nodes.first().is_some_and(|n| n.k > 0) && dag.eval_as_sym_nat(nf, ctx).is_some(),
                    None => dag.eval_as_sym_nat(expr, ctx).is_some(),
                };
                if readable { acc.church_nat_readable += 1; }
            }
            if let Some(nf_id) = res.expr.and_then(encode_nf) { acc.add_class(nf_id, 1, src_id); }
        }
        DagStatus::Cycle => acc.cycles += 1,
        DagStatus::WorkLimit => acc.step_limits += 1,
        DagStatus::ExpandLimit => acc.expand_limits += 1,
    }
}

/// Run an exact census over `EID`s `[start, start + count)`.
#[must_use]
pub fn census_eids(start: &BigUint, count: u64, context: u64, budget: EvalBudget) -> CensusReport {
    let fast_nat_ok = context == 0 && fast_nat_budget_ok(budget);
    let base_u64 = start.to_u64().filter(|&s| s.checked_add(count.saturating_sub(1)).is_some());
    let max_work = dag_max_work(budget);
    let acc = run_chunks(count, |lo, hi| {
        let mut acc = ChunkAcc::default();
        let mut dag = DagEngine::new(max_work, budget.max_nat_expand);
        for offset in lo..hi {
            let Some((expr, eid_big)) = next_eid_expr(start, base_u64, offset, context, fast_nat_ok, &mut acc) else { continue };
            record_dag_eval(&mut acc, &mut dag, &expr, context, eid_big, |e| encode_eid(&e, context).ok());
        }
        acc
    });
    acc.finalize(start.clone(), count, |nf| format_nf_eid(nf, context))
}

fn mark_live_assigns(e: &Expr, base: u64, live: &mut [bool]) {
    for n in &e.nodes {
        if let NodeKind::Var(v) = n.kind {
            if let Some(idx) = v.checked_sub(base).and_then(|d| usize::try_from(d).ok()) {
                if let Some(slot) = live.get_mut(idx) {
                    *slot = true;
                }
            }
        }
    }
}

fn eval_bound(
    expr: &Expr,
    depth: u64,
    env: &[Term],
    budget: EvalBudget,
    total_steps: &mut usize,
) -> Result<Term, EvalStatus> {
    if !expr_within_budget(expr, &budget) {
        return Err(EvalStatus::NodeLimit);
    }
    let res = normalize(subst_env(&Term::from_expr(expr, depth), env), budget);
    *total_steps = total_steps.saturating_add(res.steps);
    if res.status == EvalStatus::NormalForm { Ok(res.term) } else { Err(res.status) }
}

fn eval_multi_output_fid(func: &Func, context: u64, budget: EvalBudget) -> Result<usize, EvalStatus> {
    let base = context
        .checked_add(func.arity)
        .filter(|_| func.arity <= budget.max_depth as u64)
        .ok_or(EvalStatus::NodeLimit)?;
    let s = func.assigns.len();
    let mut live = vec![false; s];
    for ret in &func.returns {
        mark_live_assigns(ret, base, &mut live);
    }
    for i in (0..s).rev() {
        if live[i] {
            mark_live_assigns(&func.assigns[i], base, &mut live);
        }
    }
    let mut env = Vec::with_capacity(s);
    let mut total_steps = 0usize;
    for (i, assign) in func.assigns.iter().enumerate() {
        if !live[i] {
            env.push(Term::identity());
            continue;
        }
        let d = base.checked_add(i as u64).ok_or(EvalStatus::NodeLimit)?;
        env.push(eval_bound(assign, d, &env, budget, &mut total_steps)?);
    }
    let ret_d = base.checked_add(s as u64).ok_or(EvalStatus::NodeLimit)?;
    for ret in &func.returns {
        eval_bound(ret, ret_d, &env, budget, &mut total_steps)?;
    }
    Ok(total_steps)
}

/// Run a structural + normalization census over `FID`s `[start, start + count)`.
/// Single-output `FID`s are lowered and normalized; multi-output `FID`s evaluate shared
/// assignments once and normalize each output.
#[must_use]
pub fn census_fids(start: &BigUint, count: u64, context: u64, budget: EvalBudget) -> CensusReport {
    let acc = run_chunks(count, |lo, hi| {
        let mut acc = ChunkAcc::default();
        for offset in lo..hi {
            let fid = start + BigUint::from(offset);
            let Ok(func) = decode_fid(&fid, context) else { continue };
            if func.returns.len() == 1 {
                if let Some(expr) = lower_single_output(&func) {
                    let res = eval_expr(&expr, context, budget);
                    record_eval(&mut acc, &res, budget, fid, |t| encode_nf_eid(t, context));
                } else {
                    acc.node_limits += 1;
                }
            } else {
                match eval_multi_output_fid(&func, context, budget) {
                    Ok(steps) => {
                        acc.normal_forms += 1;
                        acc.max_steps_seen = acc.max_steps_seen.max(steps);
                    }
                    Err(status) => acc.record_limit(status),
                }
            }
        }
        acc
    });
    acc.finalize(start.clone(), count, |nf| format_nf_eid(nf, context))
}

/// Run an exact structural + normalization census over `PEID`s `[start, start + count)`,
/// normalizing each bridged expression at its own `context = pids.len()`.
#[must_use]
pub fn census_peids(start: &BigUint, count: u64, budget: EvalBudget) -> CensusReport {
    let fast_nat_ok = fast_nat_budget_ok(budget);
    let max_work = dag_max_work(budget);
    let acc = run_chunks(count, |lo, hi| {
        let mut acc = ChunkAcc::default();
        let mut dag = DagEngine::new(max_work, budget.max_nat_expand);
        for offset in lo..hi {
            let peid = start + BigUint::from(offset);
            // Law: even PEID has pids = [] and underlying EID = peid / 2 at context = 0.
            if !peid.bit(0) {
                let eid = &peid >> 1;
                if fast_nat_ok && is_mod3_eq2(&eid) {
                    acc.record_fast_nat(peid);
                    continue;
                }
                let Ok(expr) = decode_eid_auto(&eid, 0) else { continue };
                record_dag_eval(&mut acc, &mut dag, &expr, 0, peid, |e| {
                    encode_eid(&e, 0).ok().map(|n| n << 1)
                });
            } else {
                let Ok(BridgedExpr { pids, expr }) = decode_peid(&peid) else { continue };
                let ctx = pids.len() as u64;
                record_dag_eval(&mut acc, &mut dag, &expr, ctx, peid, |nf| {
                    encode_peid(&BridgedExpr { pids, expr: nf }).ok()
                });
            }
        }
        acc
    });
    acc.finalize(start.clone(), count, |nf| {
        decode_peid(nf).map_or_else(|_| nf.to_string(), |be| format_bridged_expr(&be))
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use pimp_codec::{encode_fid, Node};

    fn nd(k: u64, kind: NodeKind) -> Node { Node { k, kind } }
    fn ex(nodes: Vec<Node>) -> Expr { Expr { nodes } }
    fn nat_ex(v: u32) -> Expr { ex(vec![nd(0, NodeKind::Nat(BigUint::from(v)))]) }

    #[test]
    fn census_eids_fast_lane_equiv_classes_and_parallel_chunks() {
        let b = EvalBudget::default();
        let rep = census_eids(&BigUint::from(0u32), 5_000, 0, b);
        assert_eq!(rep.count, 5_000);
        assert!(rep.cycles > 0, "DagEngine census must catch real cycles");
        assert!(!rep.top_classes.is_empty() && rep.top_classes.len() <= TOP_K);
        for w in rep.top_classes.windows(2) {
            assert!(w[0].count > w[1].count || (w[0].count == w[1].count && w[0].nf_eid < w[1].nf_eid));
        }
        let id_c = rep.top_classes.iter().find(|c| c.nf_eid == BigUint::from(0u32)).unwrap();
        assert_eq!((&id_c.min_eid, id_c.sample_fmt.as_str()), (&BigUint::from(0u32), "λv0. v0"));
        assert!(id_c.count >= 3);

        let big_rep = census_eids(&(BigUint::from(u64::MAX) + 10u32), 30, 0, b);
        assert!(big_rep.count == 30 && big_rep.direct_nat_nf >= 10);
        assert!(census_eids(&BigUint::from(0u32), 30, 1, b).normal_forms > 0);
    }

    #[test]
    fn census_fids_multi_output_shared_and_dead_assigns() {
        let b = EvalBudget::default();
        let rep = census_fids(&BigUint::from(0u32), 5_000, 0, b);
        assert!(rep.count == 5_000 && rep.normal_forms > 3_500 && !rep.top_classes.is_empty());

        // Dead diverging assign (a0 = Ω) skipped; returns (3, 4) normalize in 0 steps.
        let omega = ex(vec![
            nd(0, NodeKind::App { right: 4 }),
            nd(1, NodeKind::App { right: 3 }), nd(0, NodeKind::Var(0)), nd(0, NodeKind::Var(0)),
            nd(1, NodeKind::App { right: 6 }), nd(0, NodeKind::Var(0)), nd(0, NodeKind::Var(0)),
        ]);
        let dead_fid = encode_fid(&Func { arity: 0, assigns: vec![omega], returns: vec![nat_ex(3), nat_ex(4)] }, 0).unwrap();
        let dead_rep = census_fids(&dead_fid, 1, 0, b);
        assert_eq!((dead_rep.normal_forms, dead_rep.step_limits), (1, 0));

        // Live shared 1-step assign (a0 = 3 2 -> 8) returned twice: evaluated once (1 step, not 2).
        let app32 = ex(vec![
            nd(0, NodeKind::App { right: 2 }),
            nd(0, NodeKind::Nat(BigUint::from(3u32))),
            nd(0, NodeKind::Nat(BigUint::from(2u32))),
        ]);
        let var0 = ex(vec![nd(0, NodeKind::Var(0))]);
        let shared_fid = encode_fid(&Func { arity: 0, assigns: vec![app32], returns: vec![var0.clone(), var0] }, 0).unwrap();
        let shared_rep = census_fids(&shared_fid, 1, 0, b);
        assert_eq!((shared_rep.normal_forms, shared_rep.max_steps_seen), (1, 1));
    }

    #[test]
    fn census_peids_enumerates_and_groups_bridged_terms() {
        let b = EvalBudget::default();
        let rep = census_peids(&BigUint::from(0u32), 5_000, b);
        assert!(rep.count == 5_000 && rep.normal_forms > 3_500 && rep.direct_nat_nf > 500 && !rep.top_classes.is_empty());
        let pe1 = census_peids(&BigUint::from(1u32), 1, b);
        assert_eq!((pe1.normal_forms, pe1.top_classes.len()), (1, 1));
        assert_eq!((&pe1.top_classes[0].nf_eid, pe1.top_classes[0].sample_fmt.as_str()), (&BigUint::from(1u32), "[P0=PID(1)] P0"));
    }
}
