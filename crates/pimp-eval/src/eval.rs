//! Pure-beta normal-order evaluator with sound native Church `Nat` fast paths.
//!
//! Zero floating-point arithmetic. Mirrors `docs/SEMANTICS.md`.

use crate::term::Term;
use num_bigint::BigUint;
use num_traits::{One, ToPrimitive, Zero};
use pimp_codec::{decode_eid, decode_eid_u64_fast, encode_eid, Expr, Func};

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
    Cycle,
    NonTerminating,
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

/// Iterative stack-safe check whether De Bruijn index `target` occurs free in `term`.
fn uses_var(term: &Term, target: u32) -> bool {
    let mut stack = vec![(term, target)];
    while let Some((cur, idx)) = stack.pop() {
        match cur {
            Term::Var(v) => {
                if *v == idx {
                    return true;
                }
            }
            Term::Lam(b) => match idx.checked_add(1) {
                Some(next) => stack.push((b, next)),
                None => return true,
            },
            Term::App(l, r) => {
                stack.push((r, idx));
                stack.push((l, idx));
            }
            Term::Nat(_) | Term::AddK(_) | Term::Acc(_) => {}
        }
    }
    false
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
                    Term::Lam(body)
                        if matches!(body.as_ref(), Term::Var(0)) || !uses_var(body, 0) =>
                    {
                        // Pure-beta (n >= 1): (λf x. f^n x) (λy. B) -> λx. B (= λy. B) when y ∉ FV(B) or B == y.
                        StepOutcome::Stepped(Term::Lam(body.clone()))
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

/// Check whether an [`Expr`] fits within `budget` before materializing a [`Term`].
pub(crate) fn expr_within_budget(expr: &Expr, budget: &EvalBudget) -> bool {
    if expr.nodes.is_empty() || expr.nodes.len() > budget.max_nodes {
        return false;
    }
    let total_lams: u64 = expr
        .nodes
        .iter()
        .fold(0u64, |acc, n| acc.saturating_add(n.k));
    total_lams <= budget.max_depth as u64
}

fn node_limit_result() -> EvalResult {
    EvalResult {
        term: Term::identity(),
        steps: 0,
        status: EvalStatus::NodeLimit,
    }
}

/// Evaluate a canonical [`Expr`] to normal form.
#[must_use]
pub fn eval_expr(expr: &Expr, context: u64, budget: EvalBudget) -> EvalResult {
    if !expr_within_budget(expr, &budget) {
        return node_limit_result();
    }
    normalize(Term::from_expr(expr, context), budget)
}

/// Decode and evaluate an `EID` to normal form.
pub fn eval_eid(
    eid: &BigUint,
    context: u64,
    budget: EvalBudget,
) -> Result<EvalResult, pimp_codec::CodecError> {
    let expr = if let Some(n) = eid.to_u64() {
        decode_eid_u64_fast(n, context)?
    } else {
        decode_eid(eid, context)?
    };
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
    let Some(base) = context.checked_add(func.arity) else {
        return vec![node_limit_result(); func.returns.len()];
    };
    let mut env: Vec<Term> = args.to_vec();
    for (i, assign) in func.assigns.iter().enumerate() {
        let Some(d) = base.checked_add(i as u64) else {
            return vec![node_limit_result(); func.returns.len()];
        };
        if !expr_within_budget(assign, &budget) {
            return vec![node_limit_result(); func.returns.len()];
        }
        let raw = Term::from_expr(assign, d);
        let bound = subst_env(&raw, &env);
        let evaled = normalize(bound, budget);
        env.push(evaled.term);
    }
    let Some(ret_d) = base.checked_add(func.assigns.len() as u64) else {
        return vec![node_limit_result(); func.returns.len()];
    };
    func.returns
        .iter()
        .map(|ret| {
            if !expr_within_budget(ret, &budget) {
                return node_limit_result();
            }
            let raw = Term::from_expr(ret, ret_d);
            let bound = subst_env(&raw, &env);
            normalize(bound, budget)
        })
        .collect()
}

/// Substitute `env` (indexed by De Bruijn level `context .. context + env.len() - 1`) into `term`
/// whose free depth is `context + env.len()`.
///
/// At root of `term`, `env[env.len() - 1]` sits at De Bruijn index `0` and `env[0]` sits at
/// index `env.len() - 1`. When substituting `env[i]` at index `0`, there are `i` remaining earlier
/// bindings below it that will also be substituted out (decrementing all higher indices `i` times),
/// so `env[i]`'s free context indices `>= 0` are shifted up by `i` to avoid capture.
pub(crate) fn subst_env(term: &Term, env: &[Term]) -> Term {
    let mut cur = term.clone();
    for (i, val) in env.iter().enumerate().rev() {
        if i == 0 {
            cur = cur.subst(0, val);
        } else {
            let shifted = val.shift(i as i32, 0);
            cur = cur.subst(0, &shifted);
        }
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

#[cfg(test)]
mod tests {
    use super::*;
    use pimp_codec::{Node, NodeKind};

    fn app(l: Term, r: Term) -> Term {
        Term::App(Box::new(l), Box::new(r))
    }

    fn nat(v: u32) -> Term {
        Term::Nat(BigUint::from(v))
    }

    fn expr_app(a: NodeKind, b: NodeKind) -> Expr {
        Expr {
            nodes: vec![
                Node { k: 0, kind: NodeKind::App { right: 2 } },
                Node { k: 0, kind: a },
                Node { k: 0, kind: b },
            ],
        }
    }

    #[test]
    fn subst_env_no_capture_with_nonzero_context() {
        // context = 1: P0 is Var(0) inside env values.
        assert_eq!(
            subst_env(&app(Term::Var(0), Term::Var(1)), &[nat(7), Term::Var(0)]),
            app(Term::Var(0), nat(7))
        );
        assert_eq!(
            subst_env(&app(Term::Var(1), Term::Var(0)), &[Term::Var(0), nat(7)]),
            app(Term::Var(0), nat(7))
        );
        let e0 = app(Term::Var(0), nat(1));
        let e1 = app(Term::Var(0), nat(2));
        assert_eq!(
            subst_env(&app(Term::Var(1), Term::Var(0)), &[e0.clone(), e1.clone()]),
            app(e0.clone(), e1.clone())
        );

        // eval_func with context = 1, 2 assigns using P0, return (a0 a1).
        let func = Func {
            arity: 0,
            assigns: vec![
                expr_app(NodeKind::Var(0), NodeKind::Nat(BigUint::from(1u32))),
                expr_app(NodeKind::Var(0), NodeKind::Nat(BigUint::from(2u32))),
            ],
            returns: vec![expr_app(NodeKind::Var(1), NodeKind::Var(2))],
        };
        let out = eval_func(&func, &[], 1, EvalBudget::default());
        assert_eq!(out.len(), 1);
        assert_eq!(out[0].status, EvalStatus::NormalForm);
        assert_eq!(out[0].term, app(e0, e1));
    }

    #[test]
    fn total_lams_saturating_prevents_overflow() {
        let expr = Expr {
            nodes: vec![
                Node { k: u64::MAX, kind: NodeKind::App { right: 2 } },
                Node { k: 1, kind: NodeKind::Nat(BigUint::from(0u32)) },
                Node { k: 0, kind: NodeKind::Nat(BigUint::from(1u32)) },
            ],
        };
        let res = eval_expr(&expr, 0, EvalBudget::default());
        assert_eq!(res.status, EvalStatus::NodeLimit);
        assert_eq!(res.steps, 0);
    }

    #[test]
    fn eval_func_enforces_budget_before_from_expr() {
        let huge = Expr { nodes: vec![Node { k: u64::MAX, kind: NodeKind::Nat(BigUint::zero()) }] };
        let ok = Expr { nodes: vec![Node { k: 0, kind: NodeKind::Nat(BigUint::from(42u32)) }] };

        let res_a = eval_func(
            &Func { arity: 0, assigns: vec![huge.clone()], returns: vec![ok.clone(), ok.clone()] },
            &[],
            0,
            EvalBudget::default(),
        );
        assert_eq!(res_a.len(), 2);
        assert!(res_a.iter().all(|r| r.status == EvalStatus::NodeLimit));

        let res_r = eval_func(
            &Func { arity: 0, assigns: vec![], returns: vec![ok, huge] },
            &[],
            0,
            EvalBudget::default(),
        );
        assert_eq!(res_r.len(), 2);
        assert_eq!(res_r[0].status, EvalStatus::NormalForm);
        assert_eq!(res_r[1].status, EvalStatus::NodeLimit);
    }

    #[test]
    fn constant_lambda_pure_beta_fast_path() {
        let huge = BigUint::from(10u32).pow(100);
        // Open constant lambda: λy. v0 (De Bruijn Lam(Var(1))) does not use var 0.
        let open_const = Term::Lam(Box::new(Term::Var(1)));
        let res = normalize(app(Term::Nat(huge.clone()), open_const.clone()), EvalBudget::default());
        assert_eq!((res.status, res.steps, res.term), (EvalStatus::NormalForm, 1, open_const));

        // Closed constant lambda: λy. 42.
        let closed_const = Term::Lam(Box::new(nat(42)));
        let res_c = normalize(app(Term::Nat(huge), closed_const.clone()), EvalBudget::default());
        assert_eq!((res_c.status, res_c.steps, res_c.term), (EvalStatus::NormalForm, 1, closed_const.clone()));

        // n == 0 must still produce identity I, not closed_const.
        let res_z = normalize(app(nat(0), closed_const), EvalBudget::default());
        assert_eq!((res_z.status, res_z.term), (EvalStatus::NormalForm, Term::identity()));

        // Non-constant lambda (λy. v0 y) uses var 0 and must expand normally for small n.
        let uses0 = Term::Lam(Box::new(app(Term::Var(1), Term::Var(0))));
        let res_u = normalize(app(nat(2), uses0), EvalBudget::default());
        assert_eq!(
            (res_u.status, res_u.term),
            (
                EvalStatus::NormalForm,
                Term::Lam(Box::new(app(Term::Var(1), app(Term::Var(1), Term::Var(0)))))
            )
        );
    }
}
