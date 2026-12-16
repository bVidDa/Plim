//! End-to-end integration tests for all unified `.xd` examples and flagship Pimp demos.

use num_bigint::BigUint;
use pimp_codec::{decode_eid, eid_to_lid, format_expr, lid_to_eid, NatToLimb};
use pimp_eval::{census_eids, census_peids, eval_lid_symbolic, EvalBudget, EvalStatus};
use pimp_xd::{run_script_file, EvalOutput, RunOptions};
use std::path::PathBuf;

fn example_path(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .join("..")
        .join("examples")
        .join(name)
}

fn big(s: &str) -> BigUint {
    s.parse::<BigUint>().expect("valid decimal BigUint literal")
}

fn assert_nat(out: &EvalOutput, expected: &str) {
    assert_eq!(out.values.len(), 1, "expected single output");
    let v = &out.values[0];
    assert_eq!(v.status, EvalStatus::NormalForm);
    assert_eq!(v.nat_value, Some(big(expected)));
}

fn assert_tuple(out: &EvalOutput, expected: &[&str]) {
    assert_eq!(
        out.values.len(),
        expected.len(),
        "tuple arity mismatch"
    );
    for (v, &exp) in out.values.iter().zip(expected.iter()) {
        assert_eq!(v.status, EvalStatus::NormalForm);
        assert_eq!(v.nat_value, Some(big(exp)));
    }
}

#[test]
fn demo_0_prelude_and_arithmetic_hybrid() {
    let prelude = run_script_file(&example_path("prelude.xd"), RunOptions::default())
        .expect("prelude.xd should run cleanly");
    assert_eq!(prelude.outputs.len(), 7);
    assert_nat(&prelude.outputs[0], "42");
    assert_nat(&prelude.outputs[1], "3345678901234567890123456789012");
    assert_nat(
        &prelude.outputs[2],
        "1219326311370217952237463801111263526900",
    );
    assert_nat(&prelude.outputs[3], "18446744073709551616");
    assert_tuple(&prelude.outputs[4], &["144", "145"]);
    assert_tuple(&prelude.outputs[5], &["7", "49"]);
    assert_nat(&prelude.outputs[6], "49");

    let hybrid = run_script_file(&example_path("arithmetic_hybrid.xd"), RunOptions::default())
        .expect("arithmetic_hybrid.xd should run cleanly");
    assert_eq!(hybrid.outputs.len(), 6);
    assert_nat(&hybrid.outputs[0], "42");
    assert_nat(&hybrid.outputs[1], "64");
    assert_nat(&hybrid.outputs[2], "16");
    assert_nat(&hybrid.outputs[3], "54");
    assert_tuple(&hybrid.outputs[4], &["9", "3"]);
    assert_nat(&hybrid.outputs[5], "2");

    // Higher-order $twice and $compose engage Limb partial evaluation and fuse to 1 Blind call.
    assert!(
        hybrid.outputs[0].stats.limb_steps > 0,
        "$twice($inc, 40) should perform Limb erasure steps"
    );
    assert!(
        hybrid.outputs[1].stats.limb_steps > 0,
        "$compose($inc, $sub(100), 37) should perform Limb erasure steps"
    );
    // Every eval in arithmetic_hybrid.xd now executes via a fused FastBlindPlan in 1 Blind call.
    for (idx, out) in hybrid.outputs.iter().enumerate() {
        assert!(
            out.stats.fused_blind_hit,
            "arithmetic_hybrid.xd eval[{idx}] should hit FastBlindPlan (fused_blind_hit == true)"
        );
        assert_eq!(
            out.stats.blind_calls, 1,
            "arithmetic_hybrid.xd eval[{idx}] should invoke Blind exactly once"
        );
    }
}

#[test]
fn demo_1_higher_order_fib_erased_and_accelerated() {
    let report = run_script_file(&example_path("higher_order_fib.xd"), RunOptions::default())
        .expect("higher_order_fib.xd should run cleanly");
    assert_eq!(report.outputs.len(), 3);

    // T = 10 steps: (F_10, 0, F_11) = (55, 0, 89), and projected F_10 = 55.
    assert_tuple(&report.outputs[0], &["55", "0", "89"]);
    assert_nat(&report.outputs[1], "55");

    // T = 16,000 steps via higher-order $mul + $twice erased into 1 accelerated Blind call.
    let out = &report.outputs[2];
    assert_eq!(out.values.len(), 3);
    for v in &out.values {
        assert_eq!(v.status, EvalStatus::NormalForm);
    }

    assert!(
        out.stats.limb_steps > 0,
        "higher-order combinators should be erased by Limb"
    );
    assert_eq!(out.stats.blind_calls, 1);
    assert_eq!(out.stats.blind_tn_calls, 1);
    assert_eq!(out.stats.total_logical_steps, BigUint::from(16_000u64));

    let f16000 = out.values[0]
        .nat_value
        .as_ref()
        .expect("F_16000 should read out as exact Nat");
    let scratch = out.values[1]
        .nat_value
        .as_ref()
        .expect("scratch register should read out as exact Nat");
    let f16001 = out.values[2]
        .nat_value
        .as_ref()
        .expect("F_16001 should read out as exact Nat");

    assert_eq!(*scratch, BigUint::from(0u32));
    assert_eq!(f16000.bits(), 11_107);
    assert_eq!(f16001.bits(), 11_108);

    let f16000_dec = f16000.to_string();
    assert!(
        f16000_dec.starts_with("283634462237"),
        "unexpected F_16000 prefix: {}",
        &f16000_dec[..f16000_dec.len().min(16)]
    );
    assert!(
        f16000_dec.ends_with("476179458875"),
        "unexpected F_16000 suffix: {}",
        &f16000_dec[f16000_dec.len().saturating_sub(16)..]
    );
}

#[test]
fn demo_2_collatz_and_counter_trillion_steps() {
    let report = run_script_file(&example_path("collatz_accel.xd"), RunOptions::default())
        .expect("collatz_accel.xd should run cleanly");
    assert_eq!(report.outputs.len(), 5);

    assert_tuple(&report.outputs[0], &["1", "1", "1000000000000", "0"]);
    assert_nat(&report.outputs[1], "1000000000000");
    assert_tuple(&report.outputs[2], &["1", "0", "0", "0"]);
    assert_tuple(&report.outputs[3], &["0", "1", "0", "0", "1"]);
    assert_tuple(&report.outputs[4], &["1", "0", "1", "1", "0"]);

    let trillion = BigUint::from(1_000_000_000_000u64);
    for (idx, out) in report.outputs.iter().enumerate() {
        assert_eq!(
            out.stats.blind_calls, 1,
            "eval[{idx}] should invoke Blind exactly once"
        );
        assert_eq!(
            out.stats.blind_tn_calls, 1,
            "eval[{idx}] should use a single T=n accelerated call"
        );
        assert_eq!(
            out.stats.total_logical_steps, trillion,
            "eval[{idx}] should account for 10^12 logical steps"
        );
    }
}

#[test]
fn demo_3_batch_census_equivalence_classes() {
    let budget = EvalBudget::default();

    let eid_rep = census_eids(&BigUint::from(0u32), 10_000, 0, budget);
    assert_eq!(eid_rep.count, 10_000);
    assert!(
        eid_rep.normal_forms > 9_500,
        "expected > 9,500 normal forms, got {}",
        eid_rep.normal_forms
    );
    assert!(
        !eid_rep.top_classes.is_empty(),
        "top equivalence classes must be populated"
    );
    assert_eq!(eid_rep.top_classes[0].nf_eid, BigUint::from(0u32));
    assert_eq!(eid_rep.top_classes[0].sample_fmt, "λv0. v0");
    assert!(
        eid_rep.distinct_nf_eids > 5_000,
        "expected > 5,000 distinct normal forms, got {}",
        eid_rep.distinct_nf_eids
    );

    let peid_rep = census_peids(&BigUint::from(0u32), 1_000, budget);
    assert_eq!(peid_rep.count, 1_000);
    assert!(
        peid_rep.normal_forms > 700,
        "expected > 700 bridged normal forms, got {}",
        peid_rep.normal_forms
    );
    assert!(
        !peid_rep.top_classes.is_empty(),
        "PEID top equivalence classes must be populated"
    );
    assert!(
        peid_rep.distinct_nf_eids > 500,
        "expected > 500 distinct bridged normal forms, got {}",
        peid_rep.distinct_nf_eids
    );
}

#[test]
fn demo_4_eid_lid_interop_and_hyper_tower() {
    let res = eval_lid_symbolic(&BigUint::from(49_893_849u64), 8_192, 65_536)
        .expect("LID 49893849 should analyze symbolically");
    assert!(res.is_church);
    assert_eq!(res.label, "N(2^(2^50331648))");
    assert_eq!(res.value_exact, None);
    assert_eq!(res.mod_7, Some(2));
    assert_eq!(res.mod_1000, Some(936));
    assert!(!res.size_rank.is_empty());
    assert!(res.work > 0);

    // Exact lossless EID <-> LID roundtrip on pure Nat-free combinator EIDs.
    let expected_fmts = [
        (0u64, "λv0. v0"),
        (1u64, "(λv0. v0) (λv0. v0)"),
        (3u64, "λv0. λv1. v0"),
        (6u64, "λv0. v0 v0"),
    ];
    for (raw_eid, expected_fmt) in expected_fmts {
        let eid = BigUint::from(raw_eid);
        let expr = decode_eid(&eid, 0).expect("EID should decode");
        assert_eq!(format_expr(&expr, 0), expected_fmt);

        let lid = eid_to_lid(&eid, 0, &mut NatToLimb::Reject)
            .expect("Nat-free EID should convert to LID");
        let roundtrip = lid_to_eid(&lid, 0).expect("LID should convert back to EID");
        assert_eq!(roundtrip, eid, "EID {raw_eid} failed EID -> LID -> EID roundtrip");
    }
}

#[test]
fn demo_5_unified_loops_and_gcd() {
    let report = run_script_file(&example_path("loops_and_gcd.xd"), RunOptions::default())
        .expect("loops_and_gcd.xd should run cleanly");
    assert_eq!(report.outputs.len(), 8);

    // Idiom 1: bounded `for (n)` with auto-canonical Blind register permutation.
    assert_nat(&report.outputs[0], "55");
    assert!(report.outputs[0].stats.fused_blind_hit && report.outputs[0].stats.blind_calls == 1);
    assert_nat(&report.outputs[1], "354224848179261915075");
    assert!(report.outputs[1].stats.fused_blind_hit && report.outputs[1].stats.blind_calls == 1);

    // Idiom 1b: multi-call `$add` loop body fused into 1 Blind::Pool call!
    assert_nat(&report.outputs[2], "354224848179261915075");
    assert!(report.outputs[2].stats.fused_blind_hit);
    assert_eq!(report.outputs[2].stats.blind_calls, 1);
    assert_eq!(report.outputs[2].stats.blind_tn_calls, 1);

    // Idiom 2: pure-functional conditional `for (1) while (cond)` (zero Blind PIDs -> Limb Tier 0A).
    assert_tuple(&report.outputs[3], &["20", "10"]);
    assert_eq!(report.outputs[3].stats.blind_calls, 0);
    assert_tuple(&report.outputs[4], &["10", "20"]);
    assert_eq!(report.outputs[4].stats.blind_calls, 0);

    // Idiom 3: bounded + guarded `for (limit) while (x)` — stops at first pass t = 14 where x = 0.
    assert_tuple(&report.outputs[5], &["14", "0", "0", "1", "0"]);
    assert!(report.outputs[5].stats.fused_blind_hit);
    assert_eq!(report.outputs[5].stats.blind_calls, 1);
    assert_eq!(report.outputs[5].stats.blind_tn_calls, 1);
    assert_eq!(
        report.outputs[5].stats.total_logical_steps,
        BigUint::from(14u64)
    );

    // Idiom 4: unbounded `while (b)` Euclidean GCD via Blind `$divmod` — fused into 1 Blind call!
    assert_nat(&report.outputs[6], "6");
    assert!(report.outputs[6].stats.fused_blind_hit);
    assert_eq!(report.outputs[6].stats.blind_calls, 1);
    assert_nat(&report.outputs[7], "21");
    assert!(report.outputs[7].stats.fused_blind_hit);
    assert_eq!(report.outputs[7].stats.blind_calls, 1);
}
