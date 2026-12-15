//! Direct execution of Pimp `.xd` scripts (single-output and multi-output `eval`).

use crate::ast::{Script, Stmt, SurfaceExpr, XdError};
use crate::compile::{compile_closed_expr, compile_func_def, CompiledEnv};
use num_bigint::BigUint;
use pimp_codec::{encode_eid, encode_fid, format_expr, lower_single_output};
use pimp_eval::{eval_as_nat, eval_expr, eval_func, EvalBudget, EvalStatus, Term};

/// Output of one `eval` statement.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EvalOutput {
    pub values: Vec<EvaluatedValue>,
}

/// One normalized return value with optional exact Church `Nat` readout.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EvaluatedValue {
    pub formatted: String,
    pub nat_value: Option<BigUint>,
    pub steps: usize,
    pub status: EvalStatus,
}

/// Compiled summary of a named `$function` or `$global`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SymbolSummary {
    pub name: String,
    pub arity: u64,
    pub assigns: usize,
    pub outputs: usize,
    pub fid: Option<BigUint>,
    pub eid: Option<BigUint>,
}

/// Full execution result of a `.xd` script.
#[derive(Clone, Debug)]
pub struct RunReport {
    pub env: CompiledEnv,
    pub symbols: Vec<SymbolSummary>,
    pub outputs: Vec<EvalOutput>,
}

fn unwind_call(expr: &SurfaceExpr) -> Option<(String, Vec<SurfaceExpr>)> {
    let mut args = Vec::new();
    let mut cur = expr;
    while let SurfaceExpr::App { func, arg } = cur {
        args.push(arg.as_ref().clone());
        cur = func;
    }
    if let SurfaceExpr::Global(name) = cur {
        args.reverse();
        Some((name.clone(), args))
    } else {
        None
    }
}

/// Execute a parsed `.xd` script, compiling all symbols and running every `eval` statement.
pub fn run_script(script: &Script, budget: EvalBudget) -> Result<RunReport, XdError> {
    let mut env = CompiledEnv::default();
    let mut symbols = Vec::new();
    let mut outputs = Vec::new();

    for stmt in &script.stmts {
        match stmt {
            Stmt::Func(def) => {
                let func = compile_func_def(def, &env)?;
                let fid = encode_fid(&func, 0)
                    .map_err(|e| XdError::new(0, format!("FID encode error: {e}")))?;
                let eid = lower_single_output(&func)
                    .map(|e| encode_eid(&e, 0))
                    .transpose()
                    .map_err(|e| XdError::new(0, format!("EID encode error: {e}")))?;
                symbols.push(SymbolSummary {
                    name: def.name.clone(),
                    arity: func.arity,
                    assigns: func.assigns.len(),
                    outputs: func.returns.len(),
                    fid: Some(fid),
                    eid,
                });
                env.funcs.insert(def.name.clone(), func);
            }
            Stmt::Global { name, expr } => {
                let compiled = compile_closed_expr(expr, &env)?;
                let eid = encode_eid(&compiled, 0)
                    .map_err(|e| XdError::new(0, format!("EID encode error: {e}")))?;
                symbols.push(SymbolSummary {
                    name: name.clone(),
                    arity: 0,
                    assigns: 0,
                    outputs: 1,
                    fid: None,
                    eid: Some(eid),
                });
                env.globals.insert(name.clone(), compiled);
            }
            Stmt::Eval(expr) => {
                // Check if this is a direct saturated call to a multi-output function.
                if let Some((name, raw_args)) = unwind_call(expr) {
                    if let Some(func) = env.funcs.get(&name) {
                        if func.returns.len() > 1 && raw_args.len() as u64 == func.arity {
                            let mut arg_terms = Vec::with_capacity(raw_args.len());
                            for a in &raw_args {
                                let ae = compile_closed_expr(a, &env)?;
                                arg_terms.push(Term::from_expr(&ae, 0));
                            }
                            let results = eval_func(func, &arg_terms, 0, budget);
                            let values = results
                                .into_iter()
                                .map(|r| {
                                    let nat_value = eval_as_nat(&r.term, budget);
                                    let formatted = r
                                        .term
                                        .to_expr(0)
                                        .map(|e| format_expr(&e, 0))
                                        .unwrap_or_else(|| format!("{:?}", r.term));
                                    EvaluatedValue {
                                        formatted,
                                        nat_value,
                                        steps: r.steps,
                                        status: r.status,
                                    }
                                })
                                .collect();
                            outputs.push(EvalOutput { values });
                            continue;
                        }
                    }
                }

                let compiled = compile_closed_expr(expr, &env)?;
                let res = eval_expr(&compiled, 0, budget);
                let nat_value = eval_as_nat(&res.term, budget);
                let formatted = res
                    .term
                    .to_expr(0)
                    .map(|e| format_expr(&e, 0))
                    .unwrap_or_else(|| format!("{:?}", res.term));
                outputs.push(EvalOutput {
                    values: vec![EvaluatedValue {
                        formatted,
                        nat_value,
                        steps: res.steps,
                        status: res.status,
                    }],
                });
            }
        }
    }

    Ok(RunReport {
        env,
        symbols,
        outputs,
    })
}
