//! High-throughput exact census engine over `eid-v1`, `fid-v1`, and `peid-v1` ranges.
//!
//! Zero floating-point arithmetic (`0` floats). Parallelized via Rayon on native targets (`wasm32`-clean).

use crate::affine_stream::SIEVE_CHUNK_SIZE;
use crate::census_fast::{
    census_eids_inner, census_fids_inner, census_peid_slice_inner, census_peids_inner,
};
use crate::eval::{eval_as_nat, EvalBudget, EvalResult, EvalStatus};
use crate::session::is_mod3_eq2;
use crate::term::Term;
use num_bigint::BigUint;
use num_traits::ToPrimitive;
use pimp_codec::{decode_eid, decode_eid_u64_fast, encode_eid, format_expr, CodecError, Expr};
use rustc_hash::FxHashMap;
use std::collections::HashMap;

const CHUNK_SIZE: u64 = SIEVE_CHUNK_SIZE as u64;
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
    /// Formally certified non-terminating subset of [`Self::cycles`] (`non_terminating <= cycles`).
    pub non_terminating: u64,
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
pub(crate) struct ChunkAcc {
    pub(crate) normal_forms: u64,
    pub(crate) cycles: u64,
    pub(crate) non_terminating: u64,
    pub(crate) step_limits: u64,
    pub(crate) node_limits: u64,
    pub(crate) expand_limits: u64,
    pub(crate) direct_nat_nf: u64,
    pub(crate) church_nat_readable: u64,
    pub(crate) max_steps_seen: usize,
    /// `nf_eid -> (count, min_src_id)` (zero-alloc `FxHashMap` `u64` fast map + `BigUint` fallback)
    pub(crate) classes_u64: FxHashMap<u64, (u64, u64)>,
    pub(crate) classes_big: HashMap<BigUint, (u64, BigUint)>,
}

impl ChunkAcc {
    #[inline]
    pub(crate) fn add_class_u64(&mut self, nf_eid: u64, count: u64, min_eid: u64) {
        self.classes_u64
            .entry(nf_eid)
            .and_modify(|(c, m)| { *c += count; if min_eid < *m { *m = min_eid; } })
            .or_insert((count, min_eid));
    }

    pub(crate) fn add_class(&mut self, nf_eid: BigUint, count: u64, min_eid: BigUint) {
        if let (Some(nf), Some(me)) = (nf_eid.to_u64(), min_eid.to_u64()) {
            self.add_class_u64(nf, count, me);
            return;
        }
        self.classes_big
            .entry(nf_eid)
            .and_modify(|(c, m)| { *c += count; if min_eid < *m { *m = min_eid.clone(); } })
            .or_insert((count, min_eid));
    }

    #[inline]
    pub(crate) fn record_fast_nat_u64_opt<const TRACK_CLASSES: bool>(&mut self, id: u64) {
        self.normal_forms += 1;
        self.direct_nat_nf += 1;
        self.church_nat_readable += 1;
        if TRACK_CLASSES { self.add_class_u64(id, 1, id); }
    }

    pub(crate) fn record_fast_nat<const TRACK_CLASSES: bool>(&mut self, id: BigUint) {
        if let Some(u) = id.to_u64() { self.record_fast_nat_u64_opt::<TRACK_CLASSES>(u); return; }
        self.normal_forms += 1;
        self.direct_nat_nf += 1;
        self.church_nat_readable += 1;
        if TRACK_CLASSES { self.add_class(id.clone(), 1, id); }
    }

    #[inline]
    pub(crate) fn record_affine_normal_opt<const TRACK_CLASSES: bool>(
        &mut self, nf_eid: u64, src_eid: u64, steps: usize, church: bool,
    ) {
        self.normal_forms += 1;
        self.max_steps_seen = self.max_steps_seen.max(steps);
        if nf_eid % 3 == 2 { self.direct_nat_nf += 1; self.church_nat_readable += 1; }
        else if church { self.church_nat_readable += 1; }
        if TRACK_CLASSES { self.add_class_u64(nf_eid, 1, src_eid); }
    }

    pub(crate) fn record_limit(&mut self, status: EvalStatus) {
        match status {
            EvalStatus::StepLimit => self.step_limits += 1,
            EvalStatus::NodeLimit => self.node_limits += 1,
            EvalStatus::ExpandLimit => self.expand_limits += 1,
            EvalStatus::Cycle => self.cycles += 1,
            EvalStatus::NonTerminating => { self.cycles += 1; self.non_terminating += 1; }
            EvalStatus::NormalForm => {}
        }
    }

    #[cfg(not(target_arch = "wasm32"))]
    pub(crate) fn merge(mut self, other: Self) -> Self {
        if other.classes_u64.len() + other.classes_big.len() > self.classes_u64.len() + self.classes_big.len() {
            return other.merge(self);
        }
        self.normal_forms += other.normal_forms;
        self.cycles += other.cycles;
        self.non_terminating += other.non_terminating;
        self.step_limits += other.step_limits;
        self.node_limits += other.node_limits;
        self.expand_limits += other.expand_limits;
        self.direct_nat_nf += other.direct_nat_nf;
        self.church_nat_readable += other.church_nat_readable;
        self.max_steps_seen = self.max_steps_seen.max(other.max_steps_seen);
        for (nf_eid, (cnt, min_eid)) in other.classes_u64 { self.add_class_u64(nf_eid, cnt, min_eid); }
        for (nf_eid, (cnt, min_eid)) in other.classes_big { self.add_class(nf_eid, cnt, min_eid); }
        self
    }

    pub(crate) fn finalize_summary(self, start: BigUint, count: u64) -> CensusReport {
        CensusReport {
            start, count, normal_forms: self.normal_forms, cycles: self.cycles,
            non_terminating: self.non_terminating, step_limits: self.step_limits,
            node_limits: self.node_limits, expand_limits: self.expand_limits,
            direct_nat_nf: self.direct_nat_nf, church_nat_readable: self.church_nat_readable,
            distinct_nf_eids: 0, max_steps_seen: self.max_steps_seen, top_classes: Vec::new(),
        }
    }

    pub(crate) fn finalize_mapped<M, F>(mut self, start: BigUint, count: u64, map_id: M, fmt: F) -> CensusReport
    where
        M: Fn(&BigUint) -> BigUint,
        F: Fn(&BigUint) -> String,
    {
        if !self.classes_big.is_empty() && !self.classes_u64.is_empty() {
            for (nf_u, (cnt, min_u)) in self.classes_u64.drain() {
                let (nf, me) = (BigUint::from(nf_u), BigUint::from(min_u));
                self.classes_big.entry(nf).and_modify(|(c, m)| { *c += cnt; if me < *m { *m = me.clone(); } }).or_insert((cnt, me));
            }
        }
        let distinct_nf_eids = self.classes_u64.len() + self.classes_big.len();
        let mut top_u64: Vec<(u64, u64, u64)> = Vec::with_capacity(TOP_K + 1);
        for (nf_eid, (cnt, min_eid)) in self.classes_u64 {
            if top_u64.len() < TOP_K || cnt > top_u64[TOP_K - 1].1 || (cnt == top_u64[TOP_K - 1].1 && nf_eid < top_u64[TOP_K - 1].0) {
                top_u64.push((nf_eid, cnt, min_eid));
                top_u64.sort_by(|(na, ca, _), (nb, cb, _)| cb.cmp(ca).then_with(|| na.cmp(nb)));
                top_u64.truncate(TOP_K);
            }
        }
        let mut top: Vec<(BigUint, u64, BigUint)> = top_u64.into_iter().map(|(n, c, m)| (BigUint::from(n), c, BigUint::from(m))).collect();
        for (nf_eid, (cnt, min_eid)) in self.classes_big {
            if top.len() < TOP_K || cnt > top[TOP_K - 1].1 || (cnt == top[TOP_K - 1].1 && nf_eid < top[TOP_K - 1].0) {
                top.push((nf_eid, cnt, min_eid));
                top.sort_by(|(na, ca, _), (nb, cb, _)| cb.cmp(ca).then_with(|| na.cmp(nb)));
                top.truncate(TOP_K);
            }
        }
        let top_classes = top.into_iter().map(|(local_nf, cnt, local_min)| EquivClass {
            sample_fmt: fmt(&local_nf),
            nf_eid: map_id(&local_nf),
            count: cnt,
            min_eid: map_id(&local_min),
        }).collect();
        CensusReport {
            start, count, normal_forms: self.normal_forms, cycles: self.cycles,
            non_terminating: self.non_terminating, step_limits: self.step_limits,
            node_limits: self.node_limits, expand_limits: self.expand_limits,
            direct_nat_nf: self.direct_nat_nf, church_nat_readable: self.church_nat_readable,
            distinct_nf_eids, max_steps_seen: self.max_steps_seen, top_classes,
        }
    }

    pub(crate) fn finalize<F: Fn(&BigUint) -> String>(self, start: BigUint, count: u64, fmt: F) -> CensusReport {
        self.finalize_mapped(start, count, Clone::clone, fmt)
    }
}

#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn run_chunks_fold<S: Send, Init: Fn() -> S + Sync, F: Fn(&mut ChunkAcc, &mut S, u64, u64) + Sync>(
    count: u64, init_state: Init, eval_chunk: F,
) -> ChunkAcc {
    use rayon::prelude::*;
    let num_chunks = count.div_ceil(CHUNK_SIZE);
    if num_chunks <= 1 {
        let (mut acc, mut st) = (ChunkAcc::default(), init_state());
        if count > 0 { eval_chunk(&mut acc, &mut st, 0, count); }
        return acc;
    }
    (0..num_chunks).into_par_iter()
        .fold(|| (ChunkAcc::default(), init_state()), |(mut acc, mut st), i| {
            eval_chunk(&mut acc, &mut st, i * CHUNK_SIZE, ((i + 1) * CHUNK_SIZE).min(count));
            (acc, st)
        })
        .map(|(acc, _)| acc)
        .reduce(ChunkAcc::default, ChunkAcc::merge)
}

#[cfg(target_arch = "wasm32")]
pub(crate) fn run_chunks_fold<S, Init: Fn() -> S, F: Fn(&mut ChunkAcc, &mut S, u64, u64)>(
    count: u64, init_state: Init, eval_chunk: F,
) -> ChunkAcc {
    let (mut acc, mut st) = (ChunkAcc::default(), init_state());
    let mut lo = 0u64;
    while lo < count {
        let hi = lo.saturating_add(CHUNK_SIZE).min(count);
        eval_chunk(&mut acc, &mut st, lo, hi);
        lo = hi;
    }
    acc
}

#[cfg(not(target_arch = "wasm32"))]
fn run_chunks<F: Fn(u64, u64) -> ChunkAcc + Sync>(count: u64, eval_chunk: F) -> ChunkAcc {
    run_chunks_fold(count, || (), |acc, (), lo, hi| {
        let chunk = eval_chunk(lo, hi);
        *acc = std::mem::take(acc).merge(chunk);
    })
}

#[cfg(target_arch = "wasm32")]
fn run_chunks<F: Fn(u64, u64) -> ChunkAcc>(count: u64, eval_chunk: F) -> ChunkAcc {
    if count == 0 { ChunkAcc::default() } else { eval_chunk(0, count) }
}

#[inline] pub(crate) fn decode_eid_auto(eid: &BigUint, ctx: u64) -> Result<Expr, CodecError> { eid.to_u64().map_or_else(|| decode_eid(eid, ctx), |n| decode_eid_u64_fast(n, ctx)) }
#[inline] fn encode_nf_eid(term: &Term, ctx: u64) -> Option<BigUint> { term.to_expr(ctx).and_then(|e| encode_eid(&e, ctx).ok()) }
#[inline] pub(crate) fn fast_nat_budget_ok(b: EvalBudget) -> bool { b.max_nodes >= 1 && b.max_depth >= 1 && b.max_steps >= 1 }
#[inline] pub(crate) fn affine_budget_ok(b: EvalBudget) -> bool { b.max_nodes >= 64 && b.max_depth >= 64 && b.max_steps >= 64 }
pub(crate) fn format_nf_eid(nf_eid: &BigUint, ctx: u64) -> String { decode_eid_auto(nf_eid, ctx).map_or_else(|_| nf_eid.to_string(), |e| format_expr(&e, ctx)) }

fn record_eval<F: FnOnce(&Term) -> Option<BigUint>>(
    acc: &mut ChunkAcc, res: &EvalResult, budget: EvalBudget, src_id: BigUint, encode_nf: F,
) {
    if res.status != EvalStatus::NormalForm { acc.record_limit(res.status); return; }
    acc.normal_forms += 1;
    acc.max_steps_seen = acc.max_steps_seen.max(res.steps);
    if matches!(res.term, Term::Nat(_)) { acc.direct_nat_nf += 1; acc.church_nat_readable += 1; }
    else if eval_as_nat(&res.term, budget).is_some() { acc.church_nat_readable += 1; }
    if let Some(nf_id) = encode_nf(&res.term) { acc.add_class(nf_id, 1, src_id); }
}

#[inline]
pub(crate) fn next_eid_expr<const TRACK_CLASSES: bool>(
    start: &BigUint, base_u64: Option<u64>, offset: u64, context: u64, fast_nat_ok: bool, acc: &mut ChunkAcc,
) -> Option<(Expr, BigUint)> {
    if let Some(eid_u64) = base_u64.map(|b| b + offset) {
        if fast_nat_ok && eid_u64 % 3 == 2 {
            acc.record_fast_nat_u64_opt::<TRACK_CLASSES>(eid_u64);
            return None;
        }
        return decode_eid_u64_fast(eid_u64, context).ok().map(|e| (e, BigUint::from(eid_u64)));
    }
    let eid = start + BigUint::from(offset);
    if fast_nat_ok && is_mod3_eq2(&eid) {
        acc.record_fast_nat::<TRACK_CLASSES>(eid);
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
            let Some((expr, eid_big)) = next_eid_expr::<true>(start, base_u64, offset, context, fast_nat_ok, &mut acc) else { continue };
            let res = eval_fn(&expr, context, budget);
            record_eval(&mut acc, &res, budget, eid_big, |t| encode_nf_eid(t, context));
        }
        acc
    });
    acc.finalize(start.clone(), count, |nf| format_nf_eid(nf, context))
}

/// Run an exact census over `EID`s `[start, start + count)` (push-sieve, 64k seed, 0-open prover).
#[must_use]
pub fn census_eids(start: &BigUint, count: u64, context: u64, budget: EvalBudget) -> CensusReport {
    census_eids_inner::<true, true>(start, count, context, budget)
}

/// Run an `O(1)`-RAM summary census over `EID`s `[start, start + count)` (skips class maps).
#[must_use]
pub fn census_eids_summary(start: &BigUint, count: u64, context: u64, budget: EvalBudget) -> CensusReport {
    census_eids_inner::<false, true>(start, count, context, budget)
}

/// Run a configurable `EID` census over `[start, start + count)` toggling `summary_only` and `prove_open`.
#[must_use]
pub fn census_eids_opts(
    start: &BigUint, count: u64, context: u64, budget: EvalBudget, summary_only: bool, prove_open: bool,
) -> CensusReport {
    match (summary_only, prove_open) {
        (false, true) => census_eids_inner::<true, true>(start, count, context, budget),
        (false, false) => census_eids_inner::<true, false>(start, count, context, budget),
        (true, true) => census_eids_inner::<false, true>(start, count, context, budget),
        (true, false) => census_eids_inner::<false, false>(start, count, context, budget),
    }
}

/// Run a structural + normalization census over `FID`s `[start, start + count)`.
#[must_use]
pub fn census_fids(start: &BigUint, count: u64, context: u64, budget: EvalBudget) -> CensusReport {
    census_fids_inner(start, count, context, budget)
}

/// Run an exact structural + normalization census over `PEID`s `[start, start + count)`.
#[must_use]
pub fn census_peids(start: &BigUint, count: u64, budget: EvalBudget) -> CensusReport {
    census_peids_inner(start, count, budget)
}

/// Run an exact census over a fixed-PID `PEID` slice `PEID(pids, start_eid + i)` (`i in 0..count`).
pub fn census_peid_slice(
    pids: &[BigUint], start_eid: &BigUint, count: u64, budget: EvalBudget,
) -> Result<CensusReport, CodecError> {
    census_peid_slice_inner(pids, start_eid, count, budget)
}

#[cfg(test)]
mod tests {
    use super::*;
    use pimp_codec::{encode_fid, Func, Node, NodeKind};

    fn nd(k: u64, kind: NodeKind) -> Node { Node { k, kind } }
    fn ex(nodes: Vec<Node>) -> Expr { Expr { nodes } }
    fn nat_ex(v: u32) -> Expr { ex(vec![nd(0, NodeKind::Nat(BigUint::from(v)))]) }

    #[test]
    fn census_eids_fast_lane_equiv_classes_and_parallel_chunks() {
        let b = EvalBudget::default();
        let rep = census_eids(&BigUint::from(0u32), 5_000, 0, b);
        assert_eq!(rep.count, 5_000);
        assert!(rep.cycles > 0 && rep.non_terminating <= rep.cycles);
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

        let omega = ex(vec![
            nd(0, NodeKind::App { right: 4 }),
            nd(1, NodeKind::App { right: 3 }), nd(0, NodeKind::Var(0)), nd(0, NodeKind::Var(0)),
            nd(1, NodeKind::App { right: 6 }), nd(0, NodeKind::Var(0)), nd(0, NodeKind::Var(0)),
        ]);
        let dead_fid = encode_fid(&Func { arity: 0, assigns: vec![omega.clone()], returns: vec![nat_ex(3), nat_ex(4)] }, 0).unwrap();
        let dead_rep = census_fids(&dead_fid, 1, 0, b);
        assert_eq!((dead_rep.normal_forms, dead_rep.step_limits, dead_rep.cycles), (1, 0, 0));

        let omega_fid = encode_fid(&Func { arity: 0, assigns: vec![], returns: vec![omega.clone()] }, 0).unwrap();
        assert_eq!(census_fids(&omega_fid, 1, 0, b).cycles, 1);
        let var0 = ex(vec![nd(0, NodeKind::Var(0))]);
        let live_omega_fid = encode_fid(&Func { arity: 0, assigns: vec![omega], returns: vec![var0.clone(), nat_ex(4)] }, 0).unwrap();
        assert_eq!(census_fids(&live_omega_fid, 1, 0, b).cycles, 1);

        let app32 = ex(vec![nd(0, NodeKind::App { right: 2 }), nd(0, NodeKind::Nat(BigUint::from(3u32))), nd(0, NodeKind::Nat(BigUint::from(2u32)))]);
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
