//! Pimp-PLIM v0.6.0 Census Engine, 0-Open Prover Escalation, FID/PEID Peek, Slice & Golf Opts Tests.
//!
//! Zero floating-point arithmetic (`0` floats).

use num_bigint::BigUint;
use pimp_codec::{decode_peid, decode_peid_u64, format_bridged_expr, PidCompileOpts, PidSlice};
use pimp_eval::{
    census_eids, census_eids_summary, census_fids, census_peid_slice, census_peids,
    golf_peid_with_opts, golf_pid_with_opts, EvalBudget, GolfConfig, GolfMetric,
};
use std::time::Instant;

fn big(n: u64) -> BigUint {
    BigUint::from(n)
}

#[test]
fn census_eids_and_summary_exact_parity_20k() {
    let budget = EvalBudget::default();
    let full = census_eids(&big(0), 20_000, 0, budget);
    let summ = census_eids_summary(&big(0), 20_000, 0, budget);

    assert_eq!(full.count, 20_000);
    assert_eq!(summ.count, 20_000);
    assert_eq!(full.normal_forms, summ.normal_forms);
    assert_eq!(full.cycles, summ.cycles);
    assert_eq!(full.non_terminating, summ.non_terminating);
    assert!(full.non_terminating <= full.cycles);
    assert_eq!(full.step_limits, summ.step_limits);
    assert_eq!(full.node_limits, summ.node_limits);
    assert_eq!(full.expand_limits, summ.expand_limits);
    assert_eq!(full.direct_nat_nf, summ.direct_nat_nf);
    assert_eq!(full.church_nat_readable, summ.church_nat_readable);
    assert_eq!(full.max_steps_seen, summ.max_steps_seen);
    assert_eq!(
        full.normal_forms + full.cycles + full.step_limits + full.node_limits + full.expand_limits,
        20_000,
    );
    assert!(full.distinct_nf_eids > 1_000);
    assert!(!full.top_classes.is_empty());
    assert_eq!(summ.distinct_nf_eids, 0);
    assert!(summ.top_classes.is_empty());

    // Exact budget parity on small budget (bypasses 64k seed)
    let small_b = EvalBudget { max_steps: 100, max_nodes: 256, ..budget };
    let sf = census_eids(&big(0), 2_000, 0, small_b);
    let ss = census_eids_summary(&big(0), 2_000, 0, small_b);
    assert_eq!(sf.normal_forms, ss.normal_forms);
    assert_eq!(sf.cycles, ss.cycles);
    assert_eq!(sf.non_terminating, ss.non_terminating);
    assert_eq!(sf.step_limits, ss.step_limits);
    assert_eq!(sf.node_limits, ss.node_limits);
    assert_eq!(sf.expand_limits, ss.expand_limits);
    assert_eq!(sf.direct_nat_nf, ss.direct_nat_nf);
    assert_eq!(sf.church_nat_readable, ss.church_nat_readable);
}

#[test]
fn census_eids_1m_zero_open_exact_counts() {
    let budget = EvalBudget::default();
    let t0 = Instant::now();
    let summ = census_eids_summary(&big(0), 1_000_000, 0, budget);
    let summ_ms = t0.elapsed().as_millis();

    let t1 = Instant::now();
    let full = census_eids(&big(0), 1_000_000, 0, budget);
    let full_ms = t1.elapsed().as_millis();

    eprintln!(
        "[census_v06 0..1M] summary={}ms full={}ms | nf={} cycles={} non_term={} open=({},{},{}) direct_nat={} church={} distinct={}",
        summ_ms, full_ms, summ.normal_forms, summ.cycles, summ.non_terminating,
        summ.step_limits, summ.node_limits, summ.expand_limits,
        summ.direct_nat_nf, summ.church_nat_readable, full.distinct_nf_eids,
    );

    // Exact 0-open invariant & bit-for-bit full == summary parity
    assert_eq!(summ.count, 1_000_000);
    assert_eq!((summ.step_limits, summ.node_limits, summ.expand_limits), (0, 0, 0));
    assert_eq!(summ.normal_forms, 999_752);
    assert_eq!(summ.cycles, 248);
    assert_eq!(summ.non_terminating, 10);
    assert!(summ.non_terminating <= summ.cycles);
    assert_eq!(summ.normal_forms + summ.cycles, 1_000_000);

    assert_eq!(full.normal_forms, summ.normal_forms);
    assert_eq!(full.cycles, summ.cycles);
    assert_eq!(full.non_terminating, summ.non_terminating);
    assert_eq!(full.step_limits, 0);
    assert_eq!(full.node_limits, 0);
    assert_eq!(full.expand_limits, 0);
    assert_eq!(full.direct_nat_nf, summ.direct_nat_nf);
    assert_eq!(full.church_nat_readable, summ.church_nat_readable);
    assert_eq!(full.max_steps_seen, summ.max_steps_seen);
    assert!(full.distinct_nf_eids > 500_000);
    assert_eq!(summ.distinct_nf_eids, 0);
    assert!(summ.top_classes.is_empty());
}

#[test]
fn census_fids_and_peids_non_oom_on_pow2_minus_1_and_u64_max() {
    let budget = EvalBudget::default();

    // FID 524_286 has assigns = 262_143 (must not OOM / quadratic blowup); 524_287 has arity = 524_287.
    let rf = census_fids(&big(524_286), 4, 0, budget);
    assert_eq!(rf.count, 4);
    assert_eq!(
        rf.normal_forms + rf.cycles + rf.step_limits + rf.node_limits + rf.expand_limits,
        4,
    );
    assert!(rf.node_limits >= 1, "FID 524_286 must hit O(1) NodeLimit guard");
    assert!(rf.normal_forms >= 1, "FID 524_287 must normalize in O(1)");

    // PEID 524_287 has num_pids = 524_287 (>= 65 -> 0-step P0 NormalForm, formatter guarded).
    let rp = census_peids(&big(524_287), 4, budget);
    assert_eq!(rp.count, 4);
    assert_eq!(
        rp.normal_forms + rp.cycles + rp.step_limits + rp.node_limits + rp.expand_limits,
        4,
    );
    assert!(rp.normal_forms >= 1);
    let cls_524287 = rp.top_classes.iter().find(|c| c.nf_eid == big(524_287)).unwrap();
    assert!(cls_524287.sample_fmt.contains("524287 PIDs"));

    // PEID u64::MAX has num_pids = 2^64 - 1 (>= 65 -> 0-step P0 NormalForm, zero OOM).
    let rmax = census_peids(&big(u64::MAX), 1, budget);
    assert_eq!((rmax.count, rmax.normal_forms, rmax.cycles, rmax.node_limits), (1, 1, 0, 0));
    assert_eq!(rmax.top_classes.len(), 1);
    assert_eq!(rmax.top_classes[0].nf_eid, big(u64::MAX));
    assert!(rmax.top_classes[0].sample_fmt.contains("PIDs"));
}

#[test]
fn census_peid_slice_exact_parity_and_global_lifting() {
    let budget = EvalBudget::default();
    let pids = vec![big(1), big(19)];
    let slice = PidSlice::new(pids.clone()).unwrap();

    let rep = census_peid_slice(&pids, &big(0), 2_000, budget).unwrap();
    let base = census_eids(&big(0), 2_000, 2, budget);

    assert_eq!(rep.count, 2_000);
    assert_eq!(rep.normal_forms, base.normal_forms);
    assert_eq!(rep.cycles, base.cycles);
    assert_eq!(rep.non_terminating, base.non_terminating);
    assert_eq!(rep.step_limits, base.step_limits);
    assert_eq!(rep.node_limits, base.node_limits);
    assert_eq!(rep.expand_limits, base.expand_limits);
    assert_eq!(rep.direct_nat_nf, base.direct_nat_nf);
    assert_eq!(rep.church_nat_readable, base.church_nat_readable);
    assert_eq!(rep.distinct_nf_eids, base.distinct_nf_eids);
    assert_eq!(rep.max_steps_seen, base.max_steps_seen);
    assert_eq!(rep.top_classes.len(), base.top_classes.len());

    for (sc, bc) in rep.top_classes.iter().zip(base.top_classes.iter()) {
        assert_eq!(sc.count, bc.count);
        assert!(slice.contains_peid(&sc.nf_eid));
        assert!(slice.contains_peid(&sc.min_eid));
        assert_eq!(sc.nf_eid, slice.peid_of_eid(&bc.nf_eid));
        assert_eq!(sc.min_eid, slice.peid_of_eid(&bc.min_eid));
        let decoded = decode_peid(&sc.nf_eid).unwrap();
        assert_eq!(decoded.pids, pids);
        assert_eq!(sc.sample_fmt, format_bridged_expr(&decoded));
    }

    // Invalid PID table rejected cleanly.
    assert!(census_peid_slice(&[big(5), big(5)], &big(0), 10, budget).is_err());
}

#[test]
fn golf_pid_and_peid_with_opts() {
    let cfg = GolfConfig { metric: GolfMetric::Nodes, ..GolfConfig::default() };
    let opt = PidCompileOpts { optimize: true };

    let g_pid = golf_pid_with_opts(&big(19), &cfg, opt).unwrap().unwrap();
    assert!(g_pid.after_nodes <= g_pid.before_nodes && g_pid.compressed_lid.is_some());

    let be = decode_peid_u64(2).unwrap();
    let g_peid = golf_peid_with_opts(&be, 16, &cfg, opt).unwrap().unwrap();
    assert!(g_peid.after_nodes <= g_peid.before_nodes && g_peid.compressed_lid.is_some());
}
