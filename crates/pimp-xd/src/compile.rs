//! Compiler from `.xd` surface functions/expressions to standalone canonical `Func` (`FID`) and `Expr` (`EID`).
//!
//! Resolves `$helper` references with automatic sharing: helpers referenced more than once
//! are bound once as local sequential assignments rather than duplicated into exponential trees.

use crate::ast::{FuncDef, SurfaceExpr, XdError};
use pimp_codec::{lower_single_output, Expr, Func};
use pimp_eval::Term;
use std::collections::{HashMap, HashSet};

/// Compiled symbol table for a `.xd` script.
#[derive(Clone, Debug, Default)]
pub struct CompiledEnv {
    pub funcs: HashMap<String, Func>,
    pub globals: HashMap<String, Expr>,
}

fn collect_globals(expr: &SurfaceExpr, counts: &mut HashMap<String, usize>) {
    match expr {
        SurfaceExpr::Nat(_) | SurfaceExpr::Local(_) => {}
        SurfaceExpr::Global(name) => *counts.entry(name.clone()).or_insert(0) += 1,
        SurfaceExpr::Lam { body, .. } => collect_globals(body, counts),
        SurfaceExpr::App { func, arg } => {
            collect_globals(func, counts);
            collect_globals(arg, counts);
        }
        SurfaceExpr::Project { target, .. } => collect_globals(target, counts),
    }
}

fn compile_surface_to_term(
    expr: &SurfaceExpr,
    locals: &[String],
    shared_globals: &HashMap<String, usize>,
    env: &CompiledEnv,
) -> Result<Term, XdError> {
    match expr {
        SurfaceExpr::Nat(n) => Ok(Term::Nat(n.clone())),
        SurfaceExpr::Local(name) => {
            let pos = locals
                .iter()
                .rposition(|s| s == name)
                .ok_or_else(|| XdError::new(0, format!("unbound variable '{name}'")))?;
            let db_idx = (locals.len() - 1 - pos) as u32;
            Ok(Term::Var(db_idx))
        }
        SurfaceExpr::Global(name) => {
            if let Some(&level) = shared_globals.get(name) {
                let db_idx = (locals.len() - 1 - level) as u32;
                return Ok(Term::Var(db_idx));
            }
            if let Some(g_expr) = env.globals.get(name) {
                return Ok(Term::from_expr(g_expr, 0));
            }
            if let Some(func) = env.funcs.get(name) {
                let single = lower_single_output(func).ok_or_else(|| {
                    XdError::new(
                        0,
                        format!(
                            "multi-output function '{name}' must be projected with '.idx' inside an expression"
                        ),
                    )
                })?;
                return Ok(Term::from_expr(&single, 0));
            }
            Err(XdError::new(0, format!("undefined symbol '{name}'")))
        }
        SurfaceExpr::Lam { params, body } => {
            let mut inner = locals.to_vec();
            inner.extend(params.iter().cloned());
            let mut t = compile_surface_to_term(body, &inner, shared_globals, env)?;
            for _ in params {
                t = Term::Lam(Box::new(t));
            }
            Ok(t)
        }
        SurfaceExpr::App { func, arg } => {
            let f = compile_surface_to_term(func, locals, shared_globals, env)?;
            let a = compile_surface_to_term(arg, locals, shared_globals, env)?;
            Ok(Term::App(Box::new(f), Box::new(a)))
        }
        SurfaceExpr::Project { target, index } => {
            // Unwind application spine `((($multi a0) a1) ... ak)` to project output `index`.
            let (head_name, args) = unwind_global_call(target).ok_or_else(|| {
                XdError::new(
                    0,
                    "projection '.idx' currently requires a direct call to a multi-output $function",
                )
            })?;
            let func = env
                .funcs
                .get(&head_name)
                .ok_or_else(|| XdError::new(0, format!("undefined function '{head_name}'")))?;
            if *index >= func.returns.len() {
                return Err(XdError::new(
                    0,
                    format!(
                        "projection index {index} out of range for '{head_name}' ({} outputs)",
                        func.returns.len()
                    ),
                ));
            }
            let projected = Func {
                arity: func.arity,
                assigns: func.assigns.clone(),
                returns: vec![func.returns[*index].clone()],
            };
            let proj_expr = lower_single_output(&projected).unwrap();
            let mut cur = Term::from_expr(&proj_expr, 0);
            for arg in args {
                let a = compile_surface_to_term(&arg, locals, shared_globals, env)?;
                cur = Term::App(Box::new(cur), Box::new(a));
            }
            Ok(cur)
        }
    }
}

fn unwind_global_call(expr: &SurfaceExpr) -> Option<(String, Vec<SurfaceExpr>)> {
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

/// Compile a `.xd` [`FuncDef`] into a standalone canonical [`Func`] (`fid-v1`).
pub fn compile_func_def(def: &FuncDef, env: &CompiledEnv) -> Result<Func, XdError> {
    let mut counts: HashMap<String, usize> = HashMap::new();
    for (_, rhs) in &def.assigns {
        collect_globals(rhs, &mut counts);
    }
    for ret in &def.returns {
        collect_globals(ret, &mut counts);
    }

    // Bind any single-output global/function referenced >= 2 times once as a leading local assign.
    let mut shared_names: Vec<String> = counts
        .into_iter()
        .filter(|(name, c)| {
            *c >= 2
                && (env.globals.contains_key(name)
                    || env.funcs.get(name).is_some_and(|f| f.returns.len() == 1))
        })
        .map(|(n, _)| n)
        .collect();
    shared_names.sort();

    let mut locals: Vec<String> = def.params.clone();
    let mut shared_globals: HashMap<String, usize> = HashMap::new();
    let mut compiled_assigns: Vec<Expr> = Vec::with_capacity(shared_names.len() + def.assigns.len());

    // Verify no duplicate parameter names.
    let unique_params: HashSet<&String> = def.params.iter().collect();
    if unique_params.len() != def.params.len() {
        return Err(XdError::new(
            0,
            format!("duplicate parameter in '{}'", def.name),
        ));
    }

    for gname in shared_names {
        let depth = locals.len() as u64;
        let base_expr = if let Some(ge) = env.globals.get(&gname) {
            ge.clone()
        } else {
            let f = &env.funcs[&gname];
            lower_single_output(f).unwrap()
        };
        // Lift closed expression into current depth (all its De Bruijn levels shift by `depth`).
        let lifted = Term::from_expr(&base_expr, 0)
            .to_expr(depth)
            .ok_or_else(|| XdError::new(0, format!("failed to lift '{gname}'")))?;
        compiled_assigns.push(lifted);
        shared_globals.insert(gname.clone(), locals.len());
        locals.push(gname);
    }

    for (lhs, rhs) in &def.assigns {
        let depth = locals.len() as u64;
        let term = compile_surface_to_term(rhs, &locals, &shared_globals, env)?;
        let expr = term
            .to_expr(depth)
            .ok_or_else(|| XdError::new(0, format!("failed to compile assignment '{lhs}'")))?;
        compiled_assigns.push(expr);
        locals.push(lhs.clone());
    }

    let ret_depth = locals.len() as u64;
    let mut compiled_returns = Vec::with_capacity(def.returns.len());
    for ret in &def.returns {
        let term = compile_surface_to_term(ret, &locals, &shared_globals, env)?;
        let expr = term
            .to_expr(ret_depth)
            .ok_or_else(|| XdError::new(0, format!("failed to compile return in '{}'", def.name)))?;
        compiled_returns.push(expr);
    }

    Ok(Func {
        arity: def.params.len() as u64,
        assigns: compiled_assigns,
        returns: compiled_returns,
    })
}

/// Compile a closed surface expression into a standalone [`Expr`] (`eid-v1`).
pub fn compile_closed_expr(expr: &SurfaceExpr, env: &CompiledEnv) -> Result<Expr, XdError> {
    let synthetic = FuncDef {
        name: "$__expr".to_string(),
        params: Vec::new(),
        assigns: Vec::new(),
        returns: vec![expr.clone()],
    };
    let func = compile_func_def(&synthetic, env)?;
    lower_single_output(&func)
        .ok_or_else(|| XdError::new(0, "expression did not produce a single output"))
}
