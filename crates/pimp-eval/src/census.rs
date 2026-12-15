//! Exact census engine over `eid-v1` and `fid-v1` ranges.
//!
//! Zero floating-point arithmetic.

use crate::eval::{eval_as_nat, eval_expr, EvalBudget, EvalStatus};
use crate::term::Term;
use num_bigint::BigUint;
use pimp_codec::{decode_eid, decode_fid, encode_eid, lower_single_output};
use std::collections::HashSet;

/// Aggregate census report over a contiguous range of `EID`s or `FID`s.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CensusReport {
    pub start: BigUint,
    pub count: u64,
    pub normal_forms: u64,
    pub step_limits: u64,
    pub node_limits: u64,
    pub expand_limits: u64,
    pub direct_nat_nf: u64,
    pub church_nat_readable: u64,
    pub distinct_nf_eids: usize,
    pub max_steps_seen: usize,
}

/// Run an exact census over `EID`s `[start, start + count)`.
#[must_use]
pub fn census_eids(start: &BigUint, count: u64, context: u64, budget: EvalBudget) -> CensusReport {
    let mut report = CensusReport {
        start: start.clone(),
        count,
        normal_forms: 0,
        step_limits: 0,
        node_limits: 0,
        expand_limits: 0,
        direct_nat_nf: 0,
        church_nat_readable: 0,
        distinct_nf_eids: 0,
        max_steps_seen: 0,
    };
    let mut seen_nfs: HashSet<BigUint> = HashSet::new();

    for offset in 0..count {
        let eid = start + BigUint::from(offset);
        let Ok(expr) = decode_eid(&eid, context) else {
            continue;
        };
        let res = eval_expr(&expr, context, budget);
        match res.status {
            EvalStatus::NormalForm => {
                report.normal_forms += 1;
                if res.steps > report.max_steps_seen {
                    report.max_steps_seen = res.steps;
                }
                if matches!(res.term, Term::Nat(_)) {
                    report.direct_nat_nf += 1;
                    report.church_nat_readable += 1;
                } else if eval_as_nat(&res.term, budget).is_some() {
                    report.church_nat_readable += 1;
                }
                if let Some(nf_expr) = res.term.to_expr(context) {
                    if let Ok(nf_eid) = encode_eid(&nf_expr, context) {
                        seen_nfs.insert(nf_eid);
                    }
                }
            }
            EvalStatus::StepLimit => report.step_limits += 1,
            EvalStatus::NodeLimit => report.node_limits += 1,
            EvalStatus::ExpandLimit => report.expand_limits += 1,
        }
    }

    report.distinct_nf_eids = seen_nfs.len();
    report
}

/// Run a structural + normalization census over `FID`s `[start, start + count)`.
/// Single-output `FID`s are lowered and normalized; multi-output `FID`s normalize each output
/// under closed `arity == 0` or report structural normal form of their lowered bodies.
#[must_use]
pub fn census_fids(start: &BigUint, count: u64, context: u64, budget: EvalBudget) -> CensusReport {
    let mut report = CensusReport {
        start: start.clone(),
        count,
        normal_forms: 0,
        step_limits: 0,
        node_limits: 0,
        expand_limits: 0,
        direct_nat_nf: 0,
        church_nat_readable: 0,
        distinct_nf_eids: 0,
        max_steps_seen: 0,
    };
    let mut seen_nfs: HashSet<BigUint> = HashSet::new();

    for offset in 0..count {
        let fid = start + BigUint::from(offset);
        let Ok(func) = decode_fid(&fid, context) else {
            continue;
        };
        if let Some(expr) = lower_single_output(&func) {
            let res = eval_expr(&expr, context, budget);
            match res.status {
                EvalStatus::NormalForm => {
                    report.normal_forms += 1;
                    if res.steps > report.max_steps_seen {
                        report.max_steps_seen = res.steps;
                    }
                    if matches!(res.term, Term::Nat(_)) {
                        report.direct_nat_nf += 1;
                        report.church_nat_readable += 1;
                    } else if eval_as_nat(&res.term, budget).is_some() {
                        report.church_nat_readable += 1;
                    }
                    if let Some(nf_expr) = res.term.to_expr(context) {
                        if let Ok(nf_eid) = encode_eid(&nf_expr, context) {
                            seen_nfs.insert(nf_eid);
                        }
                    }
                }
                EvalStatus::StepLimit => report.step_limits += 1,
                EvalStatus::NodeLimit => report.node_limits += 1,
                EvalStatus::ExpandLimit => report.expand_limits += 1,
            }
        } else {
            // Multi-output FID: normalize each return expression with assigns lowered into it.
            let mut all_nf = true;
            let mut worst_status = EvalStatus::NormalForm;
            let mut total_steps = 0usize;
            for ret in &func.returns {
                let single = pimp_codec::Func {
                    arity: func.arity,
                    assigns: func.assigns.clone(),
                    returns: vec![ret.clone()],
                };
                if let Some(expr) = lower_single_output(&single) {
                    let res = eval_expr(&expr, context, budget);
                    total_steps += res.steps;
                    if res.status != EvalStatus::NormalForm {
                        all_nf = false;
                        worst_status = res.status;
                        break;
                    }
                }
            }
            if all_nf {
                report.normal_forms += 1;
                if total_steps > report.max_steps_seen {
                    report.max_steps_seen = total_steps;
                }
            } else {
                match worst_status {
                    EvalStatus::StepLimit => report.step_limits += 1,
                    EvalStatus::NodeLimit => report.node_limits += 1,
                    EvalStatus::ExpandLimit => report.expand_limits += 1,
                    EvalStatus::NormalForm => {}
                }
            }
        }
    }

    report.distinct_nf_eids = seen_nfs.len();
    report
}
