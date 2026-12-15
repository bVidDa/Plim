//! Unified `.xd` compiler to canonical bridged `BridgedFunc` (`PFID`) and `BridgedExpr` (`PEID`).
//!
//! Lowers Blind `program`s via exact CPS Church-$W$-tuples, merges and remaps transitive `PID`
//! tables without corrupting `0..p-1`, and shares single-output helpers referenced `>= 2` times.

use crate::ast::{AssignStmt, FuncDef, SurfaceExpr, XdError};
use crate::blind_prog::CompiledBlindProgram;
use num_bigint::BigUint;
use pimp_codec::{lower_single_output, BridgedExpr, BridgedFunc, Expr, Func, Node, NodeKind};
use pimp_eval::Term;
use std::collections::{BTreeSet, HashMap, HashSet};

#[path = "loop_compile.rs"]
mod loop_compile;

/// Unified compiled symbol table for a `.xd` script (single `$`-namespace).
#[derive(Clone, Debug, Default)]
pub struct CompiledEnv {
    pub funcs: HashMap<String, BridgedFunc>,
    pub globals: HashMap<String, BridgedExpr>,
    pub blind_progs: HashMap<String, CompiledBlindProgram>,
}

impl CompiledEnv {
    /// Returns `true` if `name` is already bound as a `$function`, `$global`, or Blind `program`.
    #[must_use]
    pub fn has_symbol(&self, name: &str) -> bool {
        self.funcs.contains_key(name) || self.globals.contains_key(name) || self.blind_progs.contains_key(name)
    }
}

#[inline] fn app(f: Term, a: Term) -> Term { Term::App(Box::new(f), Box::new(a)) }
#[inline] fn lam(b: Term) -> Term { Term::Lam(Box::new(b)) }
#[inline] fn err(line: usize, msg: impl Into<String>) -> XdError { XdError::new(line, msg) }

/// Losslessly lower a single-output [`BridgedFunc`] (`returns.len() == 1`) into a [`BridgedExpr`],
/// preserving its `PID` table (`context = pids.len()`).
#[must_use]
pub fn lower_bridged_single_output(bf: &BridgedFunc) -> Option<BridgedExpr> {
    Some(BridgedExpr { pids: bf.pids.clone(), expr: lower_single_output(&bf.func)? })
}

/// Lower a multi-output [`BridgedFunc`] into a CPS tuple [`Expr`] at `context = bf.pids.len()`:
/// `λx_0..x_{k-1}. ((λa_0.. (λa_{s-1}. (λk. k R_0..R_{m-1})) A_{s-1}..) A_0)`.
fn lower_multi_output_to_cps(bf: &BridgedFunc) -> Option<Expr> {
    if bf.func.returns.is_empty() { return None; }
    let d_ret = (bf.pids.len() as u64).checked_add(bf.func.arity)?.checked_add(bf.func.assigns.len() as u64)?;
    let body = bf.func.returns.iter().fold(Term::Var(0), |acc, r| app(acc, Term::from_expr(r, d_ret).shift(1, 0)));
    let cps_ret = lam(body).to_expr(d_ret)?;
    lower_single_output(&Func { arity: bf.func.arity, assigns: bf.func.assigns.clone(), returns: vec![cps_ret] })
}

/// Remap `expr` from `sub_pids` (`0..sub_p-1`) into the merged `PID` table (`0..p-1`),
/// shifting only non-PID levels `>= sub_p` up to `embed_depth + (v - sub_p)`.
fn remap_expr_levels(
    expr: &Expr, sub_pids: &[BigUint], pid_map: &HashMap<&BigUint, u64>, embed_depth: u64,
) -> Result<Expr, XdError> {
    let sub_p = sub_pids.len() as u64;
    let mut nodes = Vec::with_capacity(expr.nodes.len());
    for node in &expr.nodes {
        let kind = match &node.kind {
            NodeKind::Var(v) if *v < sub_p => {
                let pid = &sub_pids[*v as usize];
                NodeKind::Var(*pid_map.get(pid).ok_or_else(|| err(0, format!("missing PID {pid}")))?)
            }
            NodeKind::Var(v) => NodeKind::Var(embed_depth + (*v - sub_p)),
            other => other.clone(),
        };
        nodes.push(Node { k: node.k, kind });
    }
    Ok(Expr { nodes })
}

/// Build the CPS projection combinator `λr_0 ... λr_{width-1}. r_{out}`.
fn proj_term(width: usize, out: usize, line: usize) -> Result<Term, XdError> {
    if out >= width { return Err(err(line, format!("projection output {out} out of range for width {width}"))); }
    Ok((0..width).fold(Term::Var((width - 1 - out) as u32), |t, _| lam(t)))
}

/// Apply all `W` register arguments of a Blind program (`params`, `constants`, or `0` scratch) to `head`.
fn apply_blind_registers(mut head: Term, prog: &CompiledBlindProgram, param_terms: &[Term]) -> Term {
    for c in 0..prog.width {
        let reg = if let Some(j) = prog.params.iter().position(|&r| r == c) { param_terms[j].clone() }
        else if let Some((_, val)) = prog.constants.iter().find(|(r, _)| *r == c) { Term::Nat(val.clone()) }
        else { Term::Nat(BigUint::from(0u32)) };
        head = app(head, reg);
    }
    head
}

/// Unwind nested JS calls `f(a, b)(c)` into `(callee_name, [a, b, c])` when head is `Global`.
fn unwind_global_call(expr: &SurfaceExpr) -> Option<(String, Vec<SurfaceExpr>)> {
    let (mut chunks, mut cur) = (Vec::new(), expr);
    while let SurfaceExpr::Call { callee, args } = cur { chunks.push(args.as_slice()); cur = callee; }
    let SurfaceExpr::Global(name) = cur else { return None; };
    let mut flat = Vec::new();
    for chunk in chunks.into_iter().rev() { flat.extend(chunk.iter().cloned()); }
    Some((name.clone(), flat))
}

fn collect_expr_pids(expr: &Expr, sub_pids: &[BigUint], out: &mut BTreeSet<BigUint>) {
    let sub_p = sub_pids.len() as u64;
    for node in &expr.nodes {
        if let NodeKind::Var(v) = node.kind { if v < sub_p { out.insert(sub_pids[v as usize].clone()); } }
    }
}

fn collect_pids(expr: &SurfaceExpr, env: &CompiledEnv, out: &mut BTreeSet<BigUint>) {
    match expr {
        SurfaceExpr::Nat(_) | SurfaceExpr::Local(_) => {}
        SurfaceExpr::Global(name) => {
            if let Some(prog) = env.blind_progs.get(name) { out.insert(prog.pid.clone()); }
            else if let Some(bf) = env.funcs.get(name) { out.extend(bf.pids.iter().cloned()); }
            else if let Some(be) = env.globals.get(name) { out.extend(be.pids.iter().cloned()); }
        }
        SurfaceExpr::Lam { body, .. } => collect_pids(body, env, out),
        SurfaceExpr::Call { callee, args } => {
            collect_pids(callee, env, out);
            for arg in args { collect_pids(arg, env, out); }
        }
        SurfaceExpr::Project { target, index } => {
            if let Some((name, args)) = unwind_global_call(target) {
                for arg in &args { collect_pids(arg, env, out); }
                if let Some(prog) = env.blind_progs.get(&name) { out.insert(prog.pid.clone()); return; }
                if let Some(bf) = env.funcs.get(&name) {
                    for a in &bf.func.assigns { collect_expr_pids(a, &bf.pids, out); }
                    if let Some(ret) = bf.func.returns.get(*index) { collect_expr_pids(ret, &bf.pids, out); }
                    return;
                }
            }
            collect_pids(target, env, out);
        }
        SurfaceExpr::Loop(lp) => loop_compile::collect_loop_pids(lp, env, out),
    }
}

fn collect_shareable_counts(
    expr: &SurfaceExpr, env: &CompiledEnv, in_deferred: bool, counts: &mut HashMap<String, usize>,
) {
    match expr {
        SurfaceExpr::Nat(_) | SurfaceExpr::Local(_) => {}
        SurfaceExpr::Global(name) => {
            if !in_deferred || !loop_compile::is_unsafe_to_hoist_from_deferred(name, env) { *counts.entry(name.clone()).or_insert(0) += 1; }
        }
        SurfaceExpr::Lam { body, .. } => collect_shareable_counts(body, env, true, counts),
        SurfaceExpr::Call { callee, args } => {
            if let SurfaceExpr::Global(name) = callee.as_ref() {
                if name == "$step_of" { return; }
                if name == "$tuple" { for a in args { collect_shareable_counts(a, env, in_deferred, counts); } return; }
            }
            collect_shareable_counts(callee, env, in_deferred, counts);
            for arg in args { collect_shareable_counts(arg, env, in_deferred, counts); }
        }
        SurfaceExpr::Project { target, .. } => {
            if let Some((_, args)) = unwind_global_call(target) {
                for arg in &args { collect_shareable_counts(arg, env, in_deferred, counts); }
            } else { collect_shareable_counts(target, env, in_deferred, counts); }
        }
        SurfaceExpr::Loop(lp) => loop_compile::collect_loop_shareable_counts(lp, env, in_deferred, counts),
    }
}

struct CompileCtx<'a> {
    env: &'a CompiledEnv,
    pids: &'a [BigUint],
    pid_map: HashMap<&'a BigUint, u64>,
    shared_globals: HashMap<String, usize>,
}

impl<'a> CompileCtx<'a> {
    fn depth(&self, locals: &[String]) -> u64 { (self.pids.len() + locals.len()) as u64 }
    fn pid_slot(&self, pid: &BigUint, line: usize) -> Result<u64, XdError> {
        self.pid_map.get(pid).copied().ok_or_else(|| err(line, format!("missing PID {pid}")))
    }
    fn embed(&self, expr: &Expr, sub_pids: &[BigUint], embed_depth: u64) -> Result<Term, XdError> {
        Ok(Term::from_expr(&remap_expr_levels(expr, sub_pids, &self.pid_map, embed_depth)?, embed_depth))
    }
    fn resolve_single_global(&self, name: &str, embed_depth: u64) -> Result<Term, XdError> {
        if let Some(be) = self.env.globals.get(name) { return self.embed(&be.expr, &be.pids, embed_depth); }
        if let Some(bf) = self.env.funcs.get(name) {
            let single = lower_single_output(&bf.func)
                .ok_or_else(|| err(0, format!("multi-output function '{name}' must be destructured or projected with '.idx'")))?;
            return self.embed(&single, &bf.pids, embed_depth);
        }
        if let Some(prog) = self.env.blind_progs.get(name) {
            return compile_blind_single_wrapper(prog, self.pid_slot(&prog.pid, 0)?, embed_depth);
        }
        Err(err(0, format!("undefined symbol '{name}'")))
    }
}

fn compile_blind_single_wrapper(prog: &CompiledBlindProgram, pid_slot: u64, embed_depth: u64) -> Result<Term, XdError> {
    if prog.outputs.len() != 1 {
        return Err(err(0, format!("multi-output program '{}' must be destructured or projected with '.idx'", prog.name)));
    }
    let k = prog.params.len();
    let head = Term::Var((embed_depth + k as u64 - 1 - pid_slot) as u32);
    let params: Vec<Term> = (0..k).map(|j| Term::Var((k - 1 - j) as u32)).collect();
    let body = app(apply_blind_registers(head, prog, &params), proj_term(prog.width, prog.outputs[0], 0)?);
    Ok((0..k).fold(body, |t, _| lam(t)))
}

fn compile_blind_raw_tuple(
    prog: &CompiledBlindProgram, args: &[SurfaceExpr], locals: &[String], ctx: &CompileCtx<'_>, line: usize,
) -> Result<Term, XdError> {
    if args.len() != prog.params.len() {
        return Err(err(line, format!("program '{}' expects {} argument(s), got {}", prog.name, prog.params.len(), args.len())));
    }
    let compiled: Vec<Term> = args.iter().map(|a| compile_surface(a, locals, ctx)).collect::<Result<_, _>>()?;
    let head = Term::Var((ctx.depth(locals) - 1 - ctx.pid_slot(&prog.pid, line)?) as u32);
    Ok(apply_blind_registers(head, prog, &compiled))
}

fn apply_args(mut cur: Term, args: &[SurfaceExpr], locals: &[String], ctx: &CompileCtx<'_>) -> Result<Term, XdError> {
    for arg in args { cur = app(cur, compile_surface(arg, locals, ctx)?); }
    Ok(cur)
}

fn compile_surface(expr: &SurfaceExpr, locals: &[String], ctx: &CompileCtx<'_>) -> Result<Term, XdError> {
    match expr {
        SurfaceExpr::Nat(n) => Ok(Term::Nat(n.clone())),
        SurfaceExpr::Local(name) => {
            let pos = locals.iter().rposition(|s| s == name).ok_or_else(|| err(0, format!("unbound variable '{name}'")))?;
            Ok(Term::Var((locals.len() - 1 - pos) as u32))
        }
        SurfaceExpr::Global(name) => {
            if name == "$step_of" { return Err(err(0, "'$step_of' must be called as $step_of($program)")); }
            if name == "$tuple" { return Err(err(0, "'$tuple' must be called as $tuple(v0, ...)")); }
            if let Some(&pos) = ctx.shared_globals.get(name) { return Ok(Term::Var((locals.len() - 1 - pos) as u32)); }
            ctx.resolve_single_global(name, ctx.depth(locals))
        }
        SurfaceExpr::Lam { params, body } => {
            let mut inner = locals.to_vec();
            inner.extend(params.iter().cloned());
            Ok(params.iter().fold(compile_surface(body, &inner, ctx)?, |t, _| lam(t)))
        }
        SurfaceExpr::Call { callee, args } => {
            if let SurfaceExpr::Global(name) = callee.as_ref() {
                if name == "$step_of" {
                    let [SurfaceExpr::Global(prog_name)] = args.as_slice() else {
                        return Err(err(0, "$step_of expects exactly 1 Blind $program argument"));
                    };
                    let prog = ctx.env.blind_progs.get(prog_name)
                        .ok_or_else(|| err(0, format!("$step_of target '{prog_name}' is not a Blind program")))?;
                    let p_idx = (ctx.depth(locals) - ctx.pid_slot(&prog.pid, 0)?) as u32;
                    return Ok(lam(app(Term::Var(0), Term::Var(p_idx))));
                }
                if name == "$tuple" {
                    let mut inner = locals.to_vec();
                    inner.push("\0k".into());
                    return Ok(lam(apply_args(Term::Var(0), args, &inner, ctx)?));
                }
            }
            apply_args(compile_surface(callee, locals, ctx)?, args, locals, ctx)
        }
        SurfaceExpr::Project { target, index } => {
            let (head, args) = unwind_global_call(target)
                .ok_or_else(|| err(0, "projection '.idx' requires a direct call to a $program, $function, or $tuple"))?;
            if head == "$tuple" {
                return Ok(app(compile_surface(target, locals, ctx)?, proj_term(args.len(), *index, 0)?));
            }
            if let Some(prog) = ctx.env.blind_progs.get(&head) {
                let &out = prog.outputs.get(*index)
                    .ok_or_else(|| err(0, format!("projection index {index} out of range for '{head}' ({} outputs)", prog.outputs.len())))?;
                return Ok(app(compile_blind_raw_tuple(prog, &args, locals, ctx, 0)?, proj_term(prog.width, out, 0)?));
            }
            let bf = ctx.env.funcs.get(&head).ok_or_else(|| err(0, format!("undefined symbol '{head}'")))?;
            let ret = bf.func.returns.get(*index)
                .ok_or_else(|| err(0, format!("projection index {index} out of range for '{head}' ({} outputs)", bf.func.returns.len())))?;
            let proj_expr = lower_single_output(&Func { arity: bf.func.arity, assigns: bf.func.assigns.clone(), returns: vec![ret.clone()] })
                .ok_or_else(|| err(0, format!("failed to project '{head}'")))?;
            apply_args(ctx.embed(&proj_expr, &bf.pids, ctx.depth(locals))?, &args, locals, ctx)
        }
        SurfaceExpr::Loop(lp) => Err(err(lp.line, "loop expression must be bound to an assignment LHS (e.g., x = loop(...))")),
    }
}

fn compile_destructure_rhs(
    stmt: &AssignStmt, locals: &[String], ctx: &CompileCtx<'_>,
) -> Result<(Term, usize, Vec<usize>), XdError> {
    if let SurfaceExpr::Loop(lp) = &stmt.rhs {
        return loop_compile::compile_loop_tuple(lp, &stmt.lhs, locals, ctx);
    }
    if let Some((name, args)) = unwind_global_call(&stmt.rhs) {
        if let Some(prog) = ctx.env.blind_progs.get(&name) {
            if stmt.lhs.len() != prog.outputs.len() {
                return Err(err(stmt.line, format!("expected {} binding(s) for '{name}', got {}", prog.outputs.len(), stmt.lhs.len())));
            }
            return Ok((compile_blind_raw_tuple(prog, &args, locals, ctx, stmt.line)?, prog.width, prog.outputs.clone()));
        }
        if let Some(bf) = ctx.env.funcs.get(&name).filter(|f| f.func.returns.len() >= 2) {
            let m = bf.func.returns.len();
            if stmt.lhs.len() != m { return Err(err(stmt.line, format!("expected {m} binding(s) for '{name}', got {}", stmt.lhs.len()))); }
            if args.len() as u64 != bf.func.arity {
                return Err(err(stmt.line, format!("function '{name}' expects {} argument(s), got {}", bf.func.arity, args.len())));
            }
            let cps = lower_multi_output_to_cps(bf).ok_or_else(|| err(stmt.line, format!("failed to lower '{name}'")))?;
            let cur = apply_args(ctx.embed(&cps, &bf.pids, ctx.depth(locals))?, &args, locals, ctx)?;
            return Ok((cur, m, (0..m).collect()));
        }
    }
    Ok((compile_surface(&stmt.rhs, locals, ctx)?, stmt.lhs.len(), (0..stmt.lhs.len()).collect()))
}

/// Compile a `.xd` [`FuncDef`] into a standalone canonical [`BridgedFunc`] (`pfid-v1`).
pub fn compile_func_def(def: &FuncDef, env: &CompiledEnv) -> Result<BridgedFunc, XdError> {
    if def.returns.is_empty() { return Err(err(0, format!("function '{}' must return at least one value", def.name))); }
    if def.params.iter().collect::<HashSet<_>>().len() != def.params.len() {
        return Err(err(0, format!("duplicate parameter in '{}'", def.name)));
    }
    let (mut pid_set, mut counts) = (BTreeSet::new(), HashMap::new());
    for stmt in &def.assigns {
        collect_pids(&stmt.rhs, env, &mut pid_set);
        loop_compile::collect_assign_shareable_counts(stmt, env, false, &mut counts);
    }
    for ret in &def.returns { collect_pids(ret, env, &mut pid_set); collect_shareable_counts(ret, env, false, &mut counts); }

    let pids: Vec<BigUint> = pid_set.into_iter().collect();
    if pids.first().is_some_and(|p| *p == BigUint::from(0u32)) { return Err(err(0, "Blind program PID must be >= 1")); }
    let mut shared: Vec<String> = counts.into_iter().filter(|(n, c)| {
        *c >= 2 && (env.globals.contains_key(n)
            || env.funcs.get(n).is_some_and(|f| f.func.returns.len() == 1)
            || env.blind_progs.get(n).is_some_and(|p| p.outputs.len() == 1))
    }).map(|(n, _)| n).collect();
    shared.sort();

    let pid_map = pids.iter().enumerate().map(|(i, p)| (p, i as u64)).collect();
    let mut ctx = CompileCtx { env, pids: &pids, pid_map, shared_globals: HashMap::new() };
    let mut locals = def.params.clone();
    let mut compiled_assigns = Vec::with_capacity(shared.len() + def.assigns.len());

    for gname in shared {
        let depth = ctx.depth(&locals);
        let expr = ctx.resolve_single_global(&gname, depth)?.to_expr(depth).ok_or_else(|| err(0, format!("failed to lift '{gname}'")))?;
        compiled_assigns.push(expr);
        ctx.shared_globals.insert(gname.clone(), locals.len());
        locals.push(gname);
    }
    for stmt in &def.assigns {
        if stmt.lhs.is_empty() { return Err(err(stmt.line, "assignment must bind at least one variable")); }
        let depth = ctx.depth(&locals);
        if stmt.lhs.len() == 1 {
            let term = if let SurfaceExpr::Loop(lp) = &stmt.rhs {
                loop_compile::compile_loop_single(lp, &stmt.lhs[0], &locals, &ctx)?
            } else {
                compile_surface(&stmt.rhs, &locals, &ctx)?
            };
            let expr = term.to_expr(depth)
                .ok_or_else(|| err(stmt.line, format!("failed to compile assignment '{}'", stmt.lhs[0])))?;
            compiled_assigns.push(expr);
            locals.push(stmt.lhs[0].clone());
            continue;
        }
        let (tuple_term, width, out_indices) = compile_destructure_rhs(stmt, &locals, &ctx)?;
        let tuple_pos = locals.len();
        compiled_assigns.push(tuple_term.to_expr(depth).ok_or_else(|| err(stmt.line, "failed to compile multi-output RHS"))?);
        locals.push(format!("\0tuple_{tuple_pos}"));
        for (lhs_name, out_reg) in stmt.lhs.iter().zip(out_indices) {
            let p_depth = ctx.depth(&locals);
            let proj_expr = app(Term::Var((locals.len() - 1 - tuple_pos) as u32), proj_term(width, out_reg, stmt.line)?)
                .to_expr(p_depth).ok_or_else(|| err(stmt.line, format!("failed to project '{lhs_name}'")))?;
            compiled_assigns.push(proj_expr);
            locals.push(lhs_name.clone());
        }
    }
    let ret_depth = ctx.depth(&locals);
    let mut compiled_returns = Vec::with_capacity(def.returns.len());
    for ret in &def.returns {
        compiled_returns.push(compile_surface(ret, &locals, &ctx)?.to_expr(ret_depth)
            .ok_or_else(|| err(0, format!("failed to compile return in '{}'", def.name)))?);
    }
    Ok(BridgedFunc { pids, func: Func { arity: def.params.len() as u64, assigns: compiled_assigns, returns: compiled_returns } })
}

/// Compile a closed surface expression into a standalone [`BridgedExpr`] (`peid-v1`).
pub fn compile_closed_expr(expr: &SurfaceExpr, env: &CompiledEnv) -> Result<BridgedExpr, XdError> {
    let synthetic = FuncDef { name: "$__expr".into(), params: Vec::new(), assigns: Vec::new(), returns: vec![expr.clone()] };
    lower_bridged_single_output(&compile_func_def(&synthetic, env)?).ok_or_else(|| err(0, "expression did not produce a single output"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::Stmt;
    use crate::blind_prog::parse_blind_program;
    use crate::parser::parse_script;
    use pimp_codec::{decode_peid, decode_pfid, encode_eid, encode_fid, encode_peid, encode_pfid};

    fn func_from(src: &str) -> FuncDef {
        let Stmt::Func(def) = parse_script(src).unwrap().stmts.into_iter().next().unwrap() else { panic!("expected Func"); };
        def
    }
    fn eval_from(src: &str) -> SurfaceExpr {
        let Stmt::Eval { expr, .. } = parse_script(src).unwrap().stmts.into_iter().next().unwrap() else { panic!("expected Eval"); };
        expr
    }

    #[test]
    fn pure_xd_empty_pids_and_2x_peid_pfid_law() {
        let bf = compile_func_def(&func_from("function $id(x) = x"), &CompiledEnv::default()).unwrap();
        assert!(bf.pids.is_empty());
        assert_eq!(encode_pfid(&bf).unwrap(), encode_fid(&bf.func, 0).unwrap() * 2u32);
        let be = lower_bridged_single_output(&bf).unwrap();
        assert_eq!(encode_peid(&be).unwrap(), encode_eid(&be.expr, 0).unwrap() * 2u32);
    }

    #[test]
    fn unified_blind_add_transitive_pid_remapping_and_zero_arg() {
        let mut env = CompiledEnv::default();
        let add = parse_blind_program("program $add(x,y) {\n 0=[r]\n (x||r)\n (y||r)\n}", 1).unwrap();
        let mul = parse_blind_program("program $mul(x,y) {\n 0=[r]\n [x (y||r,t) (t||y)]\n}", 1).unwrap();
        let five = parse_blind_program("program $five() {\n 0=[r]\n 5=[c]\n (c||r)\n}", 1).unwrap();
        let (add_pid, mul_pid, five_pid) = (add.pid.clone(), mul.pid.clone(), five.pid.clone());
        env.blind_progs.extend([("$add".into(), add), ("$mul".into(), mul), ("$five".into(), five)]);
        assert!(env.has_symbol("$add") && env.has_symbol("$five") && !env.has_symbol("$nope"));

        let inc = compile_func_def(&func_from("function $inc(x) = $add(x, 1)"), &env).unwrap();
        assert_eq!(inc.pids, vec![add_pid.clone()]);
        assert_eq!(decode_pfid(&encode_pfid(&inc).unwrap()).unwrap(), inc);
        env.funcs.insert("$inc".into(), inc);

        let mix = compile_func_def(&func_from("function $mix(a, b) = $mul($inc(a), $inc(b))"), &env).unwrap();
        let mut expected = vec![add_pid, mul_pid];
        expected.sort();
        assert_eq!((&mix.pids, mix.func.assigns.len()), (&expected, 1));
        assert_eq!(decode_pfid(&encode_pfid(&mix).unwrap()).unwrap(), mix);

        let f5 = compile_closed_expr(&eval_from("eval $five()"), &env).unwrap();
        assert_eq!(f5.pids, vec![five_pid]);
        assert_eq!(decode_peid(&encode_peid(&f5).unwrap()).unwrap(), f5);
    }

    #[test]
    fn divmod_and_pimp_multi_output_destructuring_and_projection() {
        let mut env = CompiledEnv::default();
        let divmod = parse_blind_program(
            "program $divmod(n, d) {\n 0=[q, rem]\n 1=[one, go]\n (n||rem, t)\n [t|go\n  (rem, d||u)\n  (one||ok, one_bak)\n  (one_bak||one)\n  (ok|d|trash)\n  (u|d|rem, d_add)\n  (u||d)\n  (d_add||d)\n  (go||trash)\n  (ok||go, q)\n ]\n}",
            1,
        ).unwrap();
        let pid = divmod.pid.clone();
        env.blind_progs.insert("$divmod".into(), divmod);

        let dm = compile_func_def(&func_from("function $dm(a, b) {\n q, r = $divmod(a, b)\n return q, r\n}"), &env).unwrap();
        assert_eq!((&dm.pids, dm.func.assigns.len(), dm.func.returns.len()), (&vec![pid.clone()], 3, 2));
        assert_eq!(decode_pfid(&encode_pfid(&dm).unwrap()).unwrap(), dm);
        env.funcs.insert("$dm".into(), dm);

        let wrap = compile_func_def(&func_from("function $wrap(x, y) {\n u, v = $dm(x, y)\n return v, u\n}"), &env).unwrap();
        assert_eq!((&wrap.pids, wrap.func.assigns.len(), wrap.func.returns.len()), (&vec![pid.clone()], 3, 2));
        assert_eq!(decode_pfid(&encode_pfid(&wrap).unwrap()).unwrap(), wrap);

        let proj = compile_closed_expr(&eval_from("eval $divmod(43, 5).1"), &env).unwrap();
        assert_eq!(proj.pids, vec![pid]);
        assert_eq!(decode_peid(&encode_peid(&proj).unwrap()).unwrap(), proj);
    }

    #[test]
    fn step_of_and_tuple_compile_to_exact_cps_bridged_expr() {
        let mut env = CompiledEnv::default();
        let fib = parse_blind_program("program $fib(a, b, t) {\n 0=[a, b, t]\n (a||t)\n (b||a, t)\n (t||b)\n}", 1).unwrap();
        let fib_pid = fib.pid.clone();
        env.blind_progs.insert("$fib".into(), fib);

        let step = compile_closed_expr(&eval_from("eval $step_of($fib)"), &env).unwrap();
        assert_eq!(step.pids, vec![fib_pid.clone()]);
        assert_eq!(step.expr.nodes, vec![
            Node { k: 1, kind: NodeKind::App { right: 2 } },
            Node { k: 0, kind: NodeKind::Var(1) },
            Node { k: 0, kind: NodeKind::Var(0) },
        ]);
        assert_eq!(decode_peid(&encode_peid(&step).unwrap()).unwrap(), step);

        let iter = compile_closed_expr(&eval_from("eval 10($step_of($fib), $tuple(0, 1, 0))"), &env).unwrap();
        assert_eq!(iter.pids, vec![fib_pid]);
        assert_eq!(decode_peid(&encode_peid(&iter).unwrap()).unwrap(), iter);
    }
}
