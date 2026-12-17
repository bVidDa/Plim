//! Pure-beta + native Church `Nat` evaluator and census engine for Pimp.
//!
//! Zero floating-point arithmetic (`0` floats). `wasm32`-clean.

pub mod affine;
pub(crate) mod affine_stream;
pub mod blind_bridge;
pub mod blind_fuse;
pub mod census;
mod census_fast;
pub mod church_blind;
pub mod dag;
mod dag_fold;
pub mod eval;
pub mod limb_bridge;
pub mod loop_compact;
pub mod loop_fuse;
mod loop_nested;
pub mod prove_bridge;
pub mod session;
mod session_prove;
pub mod sym_nat;
mod sym_nat_mod;
pub mod term;

pub use affine::{resolve_affine_u64, rule_count, AffineOutcome};

pub use blind_bridge::{
    bterm_as_nat, bterm_as_nat_with_pool, bterm_to_expr, default_pool, eval_bridged_expr,
    eval_bridged_func, eval_bridged_func_with_pool, eval_bridged_func_with_runtime,
    eval_bridged_with_pool, eval_bridged_with_runtime, eval_bterm_status_with_runtime,
    eval_bterm_with_pool, eval_bterm_with_runtime, BTerm, BlindRuntime, BlindStats,
    BorrowedBlindRuntime,
};
pub use blind_fuse::{
    compile_plan_to_pid, eval_fast_plan, eval_fast_plan_status, region_to_nodes,
    try_fuse_expr_to_plan, try_fuse_func_to_plan, FastBlindPlan, StepSpec,
    DEFAULT_UNBOUNDED_HORIZON,
};
pub use census::{
    census_eids, census_eids_opts, census_eids_summary, census_eids_with, census_fids,
    census_peid_slice, census_peids, CensusReport, EquivClass,
};
pub use church_blind::{
    recognize_compiled_pid, try_eval_compiled_church, try_eval_compiled_church_with_limits,
    try_eval_compiled_pid, ChurchBlindResult, CompiledPid, DEFAULT_CHURCH_MAX_NODES,
};
pub use dag::{DagEngine, DagId, DagInfo, DagNode, DagResult, DagStatus};
pub use eval::{
    eval_as_nat, eval_eid, eval_expr, eval_func, normal_form_eid, normalize, EvalBudget,
    EvalResult, EvalStatus,
};
pub use limb_bridge::{
    curry_y_expr, eval_closed_symbol_with_engine, eval_closed_symbolic_with_engine,
    eval_closed_symbolic_with_limb, eval_lid_symbolic, has_beta_redex, is_curry_y_at,
    partial_eval_dag_with_engine, partial_eval_dag_with_limb, partial_eval_with_engine,
    partial_eval_with_limb, PartialEvalStats, SymbolicTowerResult,
};
pub use limb_eval::grammar::{SizeRank, Symbol};
pub use limb_index::golf::GolfConfig;
pub use limb_index::Metric as GolfMetric;
pub use limb_prove::tree::TreeProver;
pub use prove_bridge::{
    golf_limb_nodes, golf_limb_nodes_with, golf_peid, golf_peid_with, golf_peid_with_opts,
    golf_pid, golf_pid_with, golf_pid_with_opts, prove_blind_stop, prove_eid, prove_eid_with,
    prove_lid, prove_lid_with, prove_limb_nodes, prove_limb_nodes_with, GolfReport, ProveBackend,
    ProveReport, ProveVerdict,
};
pub use session::{EvalSession, SessionEvalResult};
pub use sym_nat::{SymExpr, SymNat, SymOp, SymTetrate};
pub use term::Term;

#[cfg(test)]
mod tests {
    use super::*;
    use num_bigint::BigUint;
    use pimp_codec::{decode_eid_u64, encode_eid};

    #[test]
    fn pure_beta_church_laws() {
        let budget = EvalBudget::default();
        // 0 I -> I (EID 7 -> EID 0)
        assert_eq!(
            normal_form_eid(&BigUint::from(7u32), 0, budget).unwrap(),
            Some(BigUint::from(0u32))
        );
        // 3 2 -> 8, 2 3 -> 9, 0 5 -> I (reads as 1), 5 0 -> 0
        let t32 = Term::App(
            Box::new(Term::Nat(BigUint::from(3u32))),
            Box::new(Term::Nat(BigUint::from(2u32))),
        );
        let r32 = normalize(t32, budget);
        assert_eq!(r32.status, EvalStatus::NormalForm);
        assert_eq!(r32.term, Term::Nat(BigUint::from(8u32)));

        let t05 = Term::App(
            Box::new(Term::Nat(BigUint::from(0u32))),
            Box::new(Term::Nat(BigUint::from(5u32))),
        );
        let r05 = normalize(t05, budget);
        assert_eq!(r05.term, Term::identity()); // pure-beta: I != Nat(1)
        assert_eq!(eval_as_nat(&r05.term, budget), Some(BigUint::from(1u32)));

        let t50 = Term::App(
            Box::new(Term::Nat(BigUint::from(5u32))),
            Box::new(Term::Nat(BigUint::from(0u32))),
        );
        assert_eq!(
            normalize(t50, budget).term,
            Term::Nat(BigUint::from(0u32))
        );
    }

    #[test]
    fn huge_church_add_and_mul_in_o1() {
        let budget = EvalBudget::default();
        // add = λa b f x. a f (b f x)
        let add = Term::Lam(Box::new(Term::Lam(Box::new(Term::Lam(Box::new(
            Term::Lam(Box::new(Term::App(
                Box::new(Term::App(Box::new(Term::Var(3)), Box::new(Term::Var(1)))),
                Box::new(Term::App(
                    Box::new(Term::App(Box::new(Term::Var(2)), Box::new(Term::Var(1)))),
                    Box::new(Term::Var(0)),
                )),
            ))),
        ))))));
        // mul = λa b f. a (b f)
        let mul = Term::Lam(Box::new(Term::Lam(Box::new(Term::Lam(Box::new(
            Term::App(
                Box::new(Term::Var(2)),
                Box::new(Term::App(Box::new(Term::Var(1)), Box::new(Term::Var(0)))),
            ),
        ))))));

        let big_a: BigUint = "1000000000000000000000000000000".parse().unwrap();
        let big_b: BigUint = "2345678901234567890123456789012".parse().unwrap();

        let sum_term = Term::App(
            Box::new(Term::App(Box::new(add), Box::new(Term::Nat(big_a.clone())))),
            Box::new(Term::Nat(big_b.clone())),
        );
        assert_eq!(eval_as_nat(&sum_term, budget), Some(&big_a + &big_b));

        let prod_term = Term::App(
            Box::new(Term::App(Box::new(mul), Box::new(Term::Nat(big_a.clone())))),
            Box::new(Term::Nat(big_b.clone())),
        );
        assert_eq!(eval_as_nat(&prod_term, budget), Some(&big_a * &big_b));
    }

    #[test]
    fn term_expr_roundtrip_and_census() {
        for n in 0u64..1_000 {
            let expr = decode_eid_u64(n, 0).unwrap();
            let term = Term::from_expr(&expr, 0);
            let expr2 = term.to_expr(0).unwrap();
            assert_eq!(encode_eid(&expr2, 0).unwrap(), BigUint::from(n));
        }
        let rep = census_eids(&BigUint::from(0u32), 200, 0, EvalBudget::default());
        assert_eq!(rep.count, 200);
        assert!(rep.normal_forms > 150);
        assert!(rep.direct_nat_nf > 50);
    }
}
