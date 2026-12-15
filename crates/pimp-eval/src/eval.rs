//! Pure-beta normal-order evaluator with sound native Church `Nat` fast paths.
//!
//! Zero floating-point arithmetic. Mirrors `docs/SEMANTICS.md`.

use crate::term::Term;
use num_bigint::BigUint;
use num_traits::{One, ToPrimitive, Zero};
use pimp_codec::{decode_eid, encode_eid, Expr, Func};

/// Resource limits for evaluation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EvalBudget {
    pub max_steps: usize,
    pub max_nodes: usize,
    pub max_depth: usize,
    pub max_nat_expand: u64,
    pub max_pow_bits: u64,
}

impl Default for EvalBudget {
    fn default() -> Self {
        Self {
            max_steps: 20_000,
            max_nodes: 8_192,
            max_depth: 512,
            max_nat_expand: 256,
            max_pow_bits: 16_384,
        }
    }
}

/// Outcome status of normalization.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EvalStatus {
    NormalForm,
    StepLimit,
    NodeLimit,
    ExpandLimit,
}

/// Complete normalization result.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EvalResult {
    pub term: Term,
    pub steps: usize,
    pub status: EvalStatus,
}

enum StepOutcome {
    Stepped(Term),
    Normal,
    ExpandLimit,
}

fn step_normal(term: &Term, budget: &EvalBudget) -> StepOutcome {
    match term {
        Term::Var(_) | Term::Nat(_) | Term::AddK(_) | Term::Acc(_) => StepOutcome::Normal,
        Term::Lam(body) => match step_normal(body, budget) {
            StepOutcome::Stepped(b2) => StepOutcome::Stepped(Term::Lam(Box::new(b2))),
            other => other,
        },
        Term::App(f, x) => match f.as_ref() {
            Term::Lam(body) => StepOutcome::Stepped(body.subst(0, x)),
            Term::AddK(k) => match x.as_ref() {
                Term::Acc(v) => StepOutcome::Stepped(Term::Acc(v + k)),
                _ => match step_normal(x, budget) {
                    StepOutcome::Stepped(x2) => {
                        StepOutcome::Stepped(Term::App(f.clone(), Box::new(x2)))
                    }
                    other => other,
                },
            },
            Term::Nat(n) => {
                if n.is_zero() {
                    // Pure-beta: (λf x. x) arg -> λx. x (= I).
                    return StepOutcome::Stepped(Term::identity());
                }
                match x.as_ref() {
                    Term::AddK(k) => {
                        // Pure-beta: (λf x. f^n x) (λy. Succ^k y) = λx. Succ^(n*k) x.
                        StepOutcome::Stepped(Term::AddK(n * k))
                    }
                    Term::Nat(m) => {
                        if m.is_zero() || m.is_one() {
                            return StepOutcome::Stepped(Term::Nat(m.clone()));
                        }
                        if n.is_one() {
                            return StepOutcome::Stepped(Term::Nat(m.clone()));
                        }
                        if let Some(exp_u32) = n.to_u32() {
                            let est_bits = m.bits().saturating_mul(u64::from(exp_u32));
                            if est_bits <= budget.max_pow_bits {
                                return StepOutcome::Stepped(Term::Nat(m.pow(exp_u32)));
                            }
                        }
                        StepOutcome::ExpandLimit
                    }
                    _ => {
                        // First check if `x` itself reduces to `Nat` or `AddK` via head step
                        // ONLY when `n` exceeds `max_nat_expand`, preserving normal-order soundness
                        // when `x` is normalizing. For small `n`, expand literally per normal order!
                        if let Some(n_u64) = n.to_u64() {
                            if n_u64 <= budget.max_nat_expand {
                                let x_sh = x.shift(1, 0);
                                let mut body = Term::Var(0);
                                for _ in 0..n_u64 {
                                    body = Term::App(Box::new(x_sh.clone()), Box::new(body));
                                }
                                return StepOutcome::Stepped(Term::Lam(Box::new(body)));
                            }
                        }
                        match step_normal(x, budget) {
                            StepOutcome::Stepped(x2) => {
                                StepOutcome::Stepped(Term::App(f.clone(), Box::new(x2)))
                            }
                            StepOutcome::Normal => StepOutcome::ExpandLimit,
                            StepOutcome::ExpandLimit => StepOutcome::ExpandLimit,
                        }
                    }
                }
            }
            _ => match step_normal(f, budget) {
                StepOutcome::Stepped(f2) => {
                    StepOutcome::Stepped(Term::App(Box::new(f2), x.clone()))
                }
                StepOutcome::ExpandLimit => StepOutcome::ExpandLimit,
                StepOutcome::Normal => match step_normal(x, budget) {
                    StepOutcome::Stepped(x2) => {
                        StepOutcome::Stepped(Term::App(f.clone(), Box::new(x2)))
                    }
                    other => other,
                },
            },
        },
    }
}

/// Normalize a [`Term`] under pure-beta normal-order reduction with Church `Nat` fast paths.
#[must_use]
pub fn normalize(mut term: Term, budget: EvalBudget) -> EvalResult {
    for steps in 0..budget.max_steps {
        if term.size() > budget.max_nodes || term.depth() > budget.max_depth {
            return EvalResult {
                term,
                steps,
                status: EvalStatus::NodeLimit,
            };
        }
        match step_normal(&term, &budget) {
            StepOutcome::Stepped(next) => term = next,
            StepOutcome::Normal => {
                return EvalResult {
                    term,
                    steps,
                    status: EvalStatus::NormalForm,
                };
            }
            StepOutcome::ExpandLimit => {
                return EvalResult {
                    term,
                    steps,
                    status: EvalStatus::ExpandLimit,
                };
            }
        }
    }
    EvalResult {
        term,
        steps: budget.max_steps,
        status: EvalStatus::StepLimit,
    }
}

/// Evaluate a canonical [`Expr`] to normal form.
#[must_use]
pub fn eval_expr(expr: &Expr, context: u64, budget: EvalBudget) -> EvalResult {
    let total_lams: u64 = expr.nodes.iter().map(|n| n.k).sum();
    if expr.nodes.len() > budget.max_nodes || total_lams > budget.max_depth as u64 {
        return EvalResult {
            term: Term::identity(),
            steps: 0,
            status: EvalStatus::NodeLimit,
        };
    }
    normalize(Term::from_expr(expr, context), budget)
}

/// Decode and evaluate an `EID` to normal form.
pub fn eval_eid(
    eid: &BigUint,
    context: u64,
    budget: EvalBudget,
) -> Result<EvalResult, pimp_codec::CodecError> {
    let expr = decode_eid(eid, context)?;
    Ok(eval_expr(&expr, context, budget))
}

/// Attempt to read any [`Term`] as an exact natural number via Church readout `M AddK(1) Acc(0)`.
///
/// Works in `O(1)` for native `Nat(n)`, `I` (= 1), and Church arithmetic (`$add`, `$mul`, `$pow`)
/// even on arbitrarily large `BigUint` inputs.
#[must_use]
pub fn eval_as_nat(term: &Term, budget: EvalBudget) -> Option<BigUint> {
    if let Term::Nat(n) = term {
        return Some(n.clone());
    }
    let probe = Term::App(
        Box::new(Term::App(
            Box::new(term.clone()),
            Box::new(Term::AddK(BigUint::one())),
        )),
        Box::new(Term::Acc(BigUint::zero())),
    );
    let res = normalize(probe, budget);
    if res.status == EvalStatus::NormalForm {
        if let Term::Acc(v) = res.term {
            return Some(v);
        }
    }
    None
}

/// Evaluate a [`Func`] on `args` (`args.len() == func.arity`), evaluating sequential assignments
/// with sharing (each assignment is normalized once when finite, then substituted into downstream
/// bindings and return expressions).
#[must_use]
pub fn eval_func(func: &Func, args: &[Term], context: u64, budget: EvalBudget) -> Vec<EvalResult> {
    assert_eq!(
        args.len() as u64,
        func.arity,
        "argument count must match function arity"
    );
    let mut env: Vec<Term> = args.to_vec();
    let base = context + func.arity;
    for (i, assign) in func.assigns.iter().enumerate() {
        let d = base + i as u64;
        let raw = Term::from_expr(assign, d);
        let bound = subst_env(&raw, &env, context);
        let evaled = normalize(bound, budget);
        env.push(evaled.term);
    }
    let ret_d = base + func.assigns.len() as u64;
    func.returns
        .iter()
        .map(|ret| {
            let raw = Term::from_expr(ret, ret_d);
            let bound = subst_env(&raw, &env, context);
            normalize(bound, budget)
        })
        .collect()
}

/// Substitute `env` (indexed by De Bruijn level `context .. context + env.len() - 1`) into `term`
/// whose free depth is `context + env.len()`.
fn subst_env(term: &Term, env: &[Term], _context: u64) -> Term {
    // At root of `term`, De Bruijn index `0` is the LAST element of `env`,
    // and index `env.len() - 1` is `env[0]`.
    let mut cur = term.clone();
    for val in env.iter().rev() {
        cur = cur.subst(0, val);
    }
    cur
}

/// Helper: normalize an `EID` and re-encode its normal form back to an `EID` if closed.
pub fn normal_form_eid(
    eid: &BigUint,
    context: u64,
    budget: EvalBudget,
) -> Result<Option<BigUint>, pimp_codec::CodecError> {
    let res = eval_eid(eid, context, budget)?;
    if res.status != EvalStatus::NormalForm {
        return Ok(None);
    }
    match res.term.to_expr(context) {
        Some(nf_expr) => Ok(Some(encode_eid(&nf_expr, context)?)),
        None => Ok(None),
    }
}
