//! Pure functional `loop(...) for/while { ... }` lowering to canonical `PEID`/`PFID` terms.
//!
//! Emits exact `blind_bridge.rs` Rules **B1** (`for`), **B3** (`for..while`), and **B4** (`while`)
//! with automatic canonical register permutation for full-state Blind program loops, and falls back
//! to general CPS-tuple / bare-state lowering with direct CPS continuation passing for multi-output
//! calls (e.g., `q, r = $divmod(a, b)`) so `Limb` never duplicates multi-output Blind calls.

use super::*;
use crate::ast::{LoopClause, LoopExpr};

pub(super) fn is_unsafe_to_hoist_from_deferred(name: &str, env: &CompiledEnv) -> bool {
    if let Some(p) = env.blind_progs.get(name) { return p.params.is_empty(); }
    if let Some(be) = env.globals.get(name) { return !be.expr.nodes.first().is_some_and(|n| n.k > 0); }
    env.funcs.get(name).is_some_and(|bf| bf.func.arity == 0)
}

pub(super) fn collect_assign_shareable_counts(
    stmt: &AssignStmt, env: &CompiledEnv, in_deferred: bool, counts: &mut HashMap<String, usize>,
) {
    let skip_head = stmt.lhs.len() >= 2 && unwind_global_call(&stmt.rhs).is_some_and(|(n, args)| {
        let special = env.blind_progs.contains_key(&n) || env.funcs.get(&n).is_some_and(|f| f.func.returns.len() >= 2);
        if special { for a in &args { collect_shareable_counts(a, env, in_deferred, counts); } }
        special
    });
    if !skip_head { collect_shareable_counts(&stmt.rhs, env, in_deferred, counts); }
}

pub(super) fn collect_loop_pids(lp: &LoopExpr, env: &CompiledEnv, out: &mut BTreeSet<BigUint>) {
    for e in &lp.inits { collect_pids(e, env, out); }
    match &lp.clause {
        LoopClause::For(e) | LoopClause::While(e) => collect_pids(e, env, out),
        LoopClause::ForWhile { count, cond } => { collect_pids(count, env, out); collect_pids(cond, env, out); }
    }
    for s in &lp.assigns { collect_pids(&s.rhs, env, out); }
    for r in &lp.returns { collect_pids(r, env, out); }
}

pub(super) fn collect_loop_shareable_counts(
    lp: &LoopExpr, env: &CompiledEnv, in_deferred: bool, counts: &mut HashMap<String, usize>,
) {
    for e in &lp.inits { collect_shareable_counts(e, env, in_deferred, counts); }
    match &lp.clause {
        LoopClause::For(c) => collect_shareable_counts(c, env, in_deferred, counts),
        LoopClause::While(c) => collect_shareable_counts(c, env, true, counts),
        LoopClause::ForWhile { count, cond } => {
            collect_shareable_counts(count, env, in_deferred, counts);
            collect_shareable_counts(cond, env, true, counts);
        }
    }
    for s in &lp.assigns { collect_assign_shareable_counts(s, env, true, counts); }
    for r in &lp.returns { collect_shareable_counts(r, env, true, counts); }
}

/// Canonical 11-node Curry fixpoint combinator `Y = λf. (λx. f (x x)) (λx. f (x x))`.
pub(super) fn y_combinator() -> Term {
    let half = lam(app(Term::Var(1), app(Term::Var(0), Term::Var(0))));
    lam(app(half.clone(), half))
}

fn validate_loop(lp: &LoopExpr, state_names: &[String]) -> Result<(), XdError> {
    if lp.inits.is_empty() {
        return Err(err(lp.line, "loop requires at least one initial value"));
    }
    if lp.inits.len() != lp.returns.len() {
        return Err(err(
            lp.line,
            format!("loop arity mismatch: {} init(s) vs {} return(s)", lp.inits.len(), lp.returns.len()),
        ));
    }
    if state_names.len() != lp.inits.len() {
        return Err(err(
            lp.line,
            format!("loop binding arity mismatch: {} LHS binding(s) vs {} loop state(s)", state_names.len(), lp.inits.len()),
        ));
    }
    if state_names.iter().collect::<HashSet<_>>().len() != state_names.len() {
        return Err(err(lp.line, "duplicate state variable in loop binding"));
    }
    Ok(())
}

struct FastBlindMatch<'a> {
    prog: &'a CompiledBlindProgram,
    canon: Vec<usize>,
    guard_reg: Option<usize>,
}

fn try_fast_blind_loop<'a>(
    lp: &LoopExpr, state_names: &[String], ctx: &CompileCtx<'a>,
) -> Option<FastBlindMatch<'a>> {
    if lp.assigns.len() != 1 { return None; }
    let assign = &lp.assigns[0];
    let w = state_names.len();
    if assign.lhs.len() != w || assign.lhs.iter().collect::<HashSet<_>>().len() != w { return None; }
    let (prog_name, args) = unwind_global_call(&assign.rhs)?;
    let prog = ctx.env.blind_progs.get(&prog_name)?;
    if prog.width != w || !prog.constants.is_empty() || prog.params.len() != w || prog.outputs != prog.params {
        return None;
    }
    if args.len() != w || !args.iter().zip(state_names).all(|(a, s)| matches!(a, SurfaceExpr::Local(v) if v == s)) {
        return None;
    }
    if !lp.returns.iter().zip(&assign.lhs).all(|(r, l)| matches!(r, SurfaceExpr::Local(v) if v == l)) {
        return None;
    }
    let mut canon = vec![None; w];
    for (j, &r) in prog.params.iter().enumerate() {
        if r >= w || canon[r].is_some() { return None; }
        canon[r] = Some(j);
    }
    let guard_reg = match &lp.clause {
        LoopClause::For(_) => None,
        LoopClause::ForWhile { cond, .. } | LoopClause::While(cond) => {
            let SurfaceExpr::Local(var) = cond.as_ref() else { return None };
            let j = state_names.iter().position(|s| s == var)?;
            Some(prog.params[j])
        }
    };
    Some(FastBlindMatch { prog, canon: canon.into_iter().map(Option::unwrap).collect(), guard_reg })
}

fn emit_fast_blind_loop(
    lp: &LoopExpr, m: &FastBlindMatch<'_>, locals: &[String], ctx: &CompileCtx<'_>,
) -> Result<(Term, usize, Vec<usize>), XdError> {
    let w = m.prog.width;
    let d = ctx.depth(locals);
    let pid_slot = ctx.pid_slot(&m.prog.pid, lp.line)?;
    let init_terms: Vec<Term> = lp.inits.iter().map(|e| compile_surface(e, locals, ctx)).collect::<Result<_, _>>()?;
    let s0 = lam((0..w).fold(Term::Var(0), |acc, r| app(acc, init_terms[m.canon[r]].shift(1, 0))));
    let term = match &lp.clause {
        LoopClause::For(count) => {
            let count_t = compile_surface(count, locals, ctx)?;
            let stepper = lam(app(Term::Var(0), Term::Var((d - pid_slot) as u32)));
            app(app(count_t, stepper), s0)
        }
        LoopClause::ForWhile { count, .. } => {
            let count_t = compile_surface(count, locals, ctx)?;
            let pi_g = proj_term(w, m.guard_reg.expect("ForWhile guard"), lp.line)?;
            let p_idx = (d + 1 - pid_slot) as u32;
            let gstep = lam(app(app(app(Term::Var(0), pi_g), lam(app(Term::Var(1), Term::Var(p_idx)))), Term::Var(0)));
            app(app(count_t, gstep), s0)
        }
        LoopClause::While(_) => {
            let pi_g = proj_term(w, m.guard_reg.expect("While guard"), lp.line)?;
            let p_idx = (d + 2 - pid_slot) as u32;
            let then_lam = lam(app(Term::Var(2), app(Term::Var(1), Term::Var(p_idx))));
            let rec_body = lam(lam(app(app(app(Term::Var(0), pi_g), then_lam), Term::Var(0))));
            app(app(y_combinator(), rec_body), s0)
        }
    };
    Ok((term, w, m.prog.params.clone()))
}

fn expr_mentions_any(expr: &SurfaceExpr, names: &[String]) -> bool {
    match expr {
        SurfaceExpr::Nat(_) | SurfaceExpr::Global(_) => false,
        SurfaceExpr::Local(v) => names.iter().any(|n| n == v),
        SurfaceExpr::Lam { body, .. } => expr_mentions_any(body, names),
        SurfaceExpr::Call { callee, args } => {
            expr_mentions_any(callee, names) || args.iter().any(|a| expr_mentions_any(a, names))
        }
        SurfaceExpr::Project { target, .. } => expr_mentions_any(target, names),
        SurfaceExpr::Loop(lp) => {
            let in_clause = match &lp.clause {
                LoopClause::For(c) | LoopClause::While(c) => expr_mentions_any(c, names),
                LoopClause::ForWhile { count, cond } => {
                    expr_mentions_any(count, names) || expr_mentions_any(cond, names)
                }
            };
            in_clause
                || lp.inits.iter().any(|e| expr_mentions_any(e, names))
                || lp.assigns.iter().any(|a| expr_mentions_any(&a.rhs, names))
                || lp.returns.iter().any(|r| expr_mentions_any(r, names))
        }
    }
}

fn compile_loop_body(
    assigns: &[AssignStmt], returns: &[SurfaceExpr], locals: &[String], ctx: &CompileCtx<'_>,
) -> Result<Term, XdError> {
    let Some((stmt, rest)) = assigns.split_first() else {
        if returns.len() == 1 {
            return compile_surface(&returns[0], locals, ctx);
        }
        let mut inner = locals.to_vec();
        inner.push("\0k".into());
        let mut body = Term::Var(0);
        for ret in returns {
            body = app(body, compile_surface(ret, &inner, ctx)?);
        }
        return Ok(lam(body));
    };
    if stmt.lhs.is_empty() {
        return Err(err(stmt.line, "assignment must bind at least one variable"));
    }
    if stmt.lhs.len() == 1 {
        let rhs = if let SurfaceExpr::Loop(inner_lp) = &stmt.rhs {
            compile_loop_single(inner_lp, &stmt.lhs[0], locals, ctx)?
        } else {
            compile_surface(&stmt.rhs, locals, ctx)?
        };
        let mut inner = locals.to_vec();
        inner.push(stmt.lhs[0].clone());
        let cont = compile_loop_body(rest, returns, &inner, ctx)?;
        return Ok(app(lam(cont), rhs));
    }
    let (tuple_term, width, out_indices) = compile_destructure_rhs(stmt, locals, ctx)?;
    let mut slot_names = vec!["\0_".to_string(); width];
    let mut occupied = vec![false; width];
    let mut aliases = Vec::new();
    for (lhs_name, &out_reg) in stmt.lhs.iter().zip(&out_indices) {
        if out_reg >= width {
            return Err(err(stmt.line, format!("output register {out_reg} out of range for width {width}")));
        }
        if !occupied[out_reg] {
            slot_names[out_reg] = lhs_name.clone();
            occupied[out_reg] = true;
        } else {
            aliases.push((lhs_name.clone(), out_reg));
        }
    }
    let mut inner = locals.to_vec();
    inner.extend(slot_names);
    for (alias_name, _) in &aliases {
        inner.push(alias_name.clone());
    }
    let mut body = compile_loop_body(rest, returns, &inner, ctx)?;
    for (idx, (_, out_reg)) in aliases.iter().enumerate().rev() {
        body = app(lam(body), Term::Var((width + idx - 1 - *out_reg) as u32));
    }
    let cont = (0..width).fold(body, |t, _| lam(t));
    Ok(app(tuple_term, cont))
}

fn compile_cond_under_s(
    cond: &SurfaceExpr, state_names: &[String], locals_with_s: &[String], ctx: &CompileCtx<'_>,
) -> Result<Term, XdError> {
    if state_names.len() == 1 || !expr_mentions_any(cond, state_names) {
        return compile_surface(cond, locals_with_s, ctx);
    }
    let mut inner = locals_with_s.to_vec();
    inner.extend(state_names.iter().cloned());
    let body = compile_surface(cond, &inner, ctx)?;
    Ok(app(Term::Var(0), (0..state_names.len()).fold(body, |t, _| lam(t))))
}

fn emit_general_loop(
    lp: &LoopExpr, state_names: &[String], locals: &[String], ctx: &CompileCtx<'_>,
) -> Result<Term, XdError> {
    let m = state_names.len();
    let mut init_terms: Vec<Term> = lp.inits.iter().map(|e| compile_surface(e, locals, ctx)).collect::<Result<_, _>>()?;
    let s0 = if m == 1 {
        init_terms.pop().unwrap()
    } else {
        lam(init_terms.iter().fold(Term::Var(0), |acc, t| app(acc, t.shift(1, 0))))
    };
    let step = if m == 1 {
        let mut inner = locals.to_vec();
        inner.push(state_names[0].clone());
        lam(compile_loop_body(&lp.assigns, &lp.returns, &inner, ctx)?)
    } else {
        let mut inner = locals.to_vec();
        inner.push("\0s".into());
        inner.extend(state_names.iter().cloned());
        let body = compile_loop_body(&lp.assigns, &lp.returns, &inner, ctx)?;
        lam(app(Term::Var(0), (0..m).fold(body, |t, _| lam(t))))
    };
    match &lp.clause {
        LoopClause::For(count) => Ok(app(app(compile_surface(count, locals, ctx)?, step), s0)),
        LoopClause::ForWhile { count, cond } => {
            let count_t = compile_surface(count, locals, ctx)?;
            let mut locals_s = locals.to_vec();
            locals_s.push(if m == 1 { state_names[0].clone() } else { "\0s".into() });
            let cond_s = compile_cond_under_s(cond, state_names, &locals_s, ctx)?;
            let then_lam = lam(app(step.shift(2, 0), Term::Var(1)));
            let gstep = lam(app(app(cond_s, then_lam), Term::Var(0)));
            Ok(app(app(count_t, gstep), s0))
        }
        LoopClause::While(cond) => {
            let mut locals_rs = locals.to_vec();
            locals_rs.push("\0rec".into());
            locals_rs.push(if m == 1 { state_names[0].clone() } else { "\0s".into() });
            let cond_s = compile_cond_under_s(cond, state_names, &locals_rs, ctx)?;
            let then_lam = lam(app(Term::Var(2), app(step.shift(3, 0), Term::Var(1))));
            let rec_body = lam(lam(app(app(cond_s, then_lam), Term::Var(0))));
            Ok(app(app(y_combinator(), rec_body), s0))
        }
    }
}

/// Compile a single-state `x = loop(e0) ...` assignment into a bare value [`Term`].
pub(super) fn compile_loop_single(
    lp: &LoopExpr, state_name: &str, locals: &[String], ctx: &CompileCtx<'_>,
) -> Result<Term, XdError> {
    let names = [state_name.to_string()];
    validate_loop(lp, &names)?;
    if let Some(m) = try_fast_blind_loop(lp, &names, ctx) {
        let (tuple_t, _, _) = emit_fast_blind_loop(lp, &m, locals, ctx)?;
        return Ok(app(tuple_t, proj_term(1, 0, lp.line)?));
    }
    emit_general_loop(lp, &names, locals, ctx)
}

/// Compile a multi-state `a, b, ... = loop(e0, e1, ...) ...` assignment into `(tuple_term, width, out_indices)`.
pub(super) fn compile_loop_tuple(
    lp: &LoopExpr, state_names: &[String], locals: &[String], ctx: &CompileCtx<'_>,
) -> Result<(Term, usize, Vec<usize>), XdError> {
    validate_loop(lp, state_names)?;
    if let Some(m) = try_fast_blind_loop(lp, state_names, ctx) {
        return emit_fast_blind_loop(lp, &m, locals, ctx);
    }
    let t = emit_general_loop(lp, state_names, locals, ctx)?;
    Ok((t, state_names.len(), (0..state_names.len()).collect()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::Stmt;
    use crate::blind_prog::parse_blind_program;
    use crate::parser::parse_script;
    use pimp_codec::{decode_pfid, encode_pfid};
    use pimp_eval::{
        eval_bridged_func, eval_bterm_status_with_runtime, is_curry_y_at, BTerm, BlindRuntime,
        EvalBudget, EvalStatus,
    };

    fn func_from(src: &str) -> FuncDef {
        let Stmt::Func(def) = parse_script(src).unwrap().stmts.into_iter().next().unwrap() else { panic!("expected Func"); };
        def
    }

    fn contains_curry_y(expr: &Expr, ctx: u64) -> bool {
        let (mut depths, mut idx, mut d) = (Vec::new(), 0usize, ctx);
        while idx < expr.nodes.len() {
            if is_curry_y_at(&expr.nodes, idx, d).is_some() { return true; }
            let n = &expr.nodes[idx];
            let d_in = d + n.k;
            idx += 1;
            if matches!(n.kind, NodeKind::App { .. }) { depths.push(d_in); d = d_in; }
            else if let Some(pd) = depths.pop() { d = pd; }
            else { break; }
        }
        false
    }

    #[test]
    fn fast_path_rules_b1_b3_b4_with_auto_canonical_permutation() {
        let mut env = CompiledEnv::default();
        // $fib has non-identity canonical order (a, b, c) -> params != [0, 1, 2].
        let fib = parse_blind_program("program $fib(a, b, c) {\n 0=[a, b, c]\n (a||c)\n (b||a, c)\n (c||b)\n}", 1).unwrap();
        assert_ne!(fib.params, vec![0, 1, 2]);
        // Countdown program: (g, one) -> u; (u||one); (one||u); (u||one, steps) — halts when g==0, never when one==0 is guard.
        let cd = parse_blind_program(
            "program $cd(g, one, u, steps) {\n 0=[g, one, u, steps]\n (g, one||u)\n (u||one)\n (one||u)\n (u||one, steps)\n}",
            1,
        ).unwrap();
        env.blind_progs.extend([("$fib".into(), fib), ("$cd".into(), cd)]);

        // Rule B1: auto-canonical `for (n)` on `$fib`.
        let fib_fn = compile_func_def(&func_from(
            "function $fib_n(n) {\n a, b, c = loop(0, 1, 0) for (n) {\n  a, b, c = $fib(a, b, c)\n  return a, b, c\n }\n return a\n}",
        ), &env).unwrap();
        assert_eq!(decode_pfid(&encode_pfid(&fib_fn).unwrap()).unwrap(), fib_fn);
        assert!(!contains_curry_y(&fib_fn.func.assigns[0], 2));
        let (out, stats) = eval_bridged_func(&fib_fn, &[BTerm::Nat(BigUint::from(20u32))], EvalBudget::default()).unwrap();
        assert_eq!((&out[0], stats.blind_calls, stats.blind_tn_calls), (&BTerm::Nat(BigUint::from(6765u32)), 1, 1));

        // Rule B3: `for (limit) while (g)` on `$cd`.
        let b3_fn = compile_func_def(&func_from(
            "function $run_b3(limit, start) {\n g, one, u, steps = loop(start, 1, 0, 0) for (limit) while (g) {\n  g, one, u, steps = $cd(g, one, u, steps)\n  return g, one, u, steps\n }\n return steps\n}",
        ), &env).unwrap();
        assert_eq!(decode_pfid(&encode_pfid(&b3_fn).unwrap()).unwrap(), b3_fn);
        assert!(!contains_curry_y(&b3_fn.func.assigns[0], 3));
        let (out3, st3) = eval_bridged_func(
            &b3_fn, &[BTerm::Nat(BigUint::from(1000u32)), BTerm::Nat(BigUint::from(75u32))], EvalBudget::default(),
        ).unwrap();
        assert_eq!((&out3[0], st3.blind_calls, st3.blind_tn_calls), (&BTerm::Nat(BigUint::from(75u32)), 1, 1));

        // Rule B4: `while (g)` halts in 1 call; `while (one)` proves NonTerminating!
        let b4_halt = compile_func_def(&func_from(
            "function $run_b4(start) {\n g, one, u, steps = loop(start, 1, 0, 0) while (g) {\n  g, one, u, steps = $cd(g, one, u, steps)\n  return g, one, u, steps\n }\n return steps\n}",
        ), &env).unwrap();
        assert_eq!(decode_pfid(&encode_pfid(&b4_halt).unwrap()).unwrap(), b4_halt);
        assert!(contains_curry_y(&b4_halt.func.assigns[0], 2));
        let (out4, st4) = eval_bridged_func(&b4_halt, &[BTerm::Nat(BigUint::from(50u32))], EvalBudget::default()).unwrap();
        assert_eq!((&out4[0], st4.blind_calls, st4.blind_tn_calls), (&BTerm::Nat(BigUint::from(50u32)), 1, 1));

        let b4_never = compile_func_def(&func_from(
            "function $never(start) {\n g, one, u, steps = loop(start, 1, 0, 0) while (one) {\n  g, one, u, steps = $cd(g, one, u, steps)\n  return g, one, u, steps\n }\n return steps\n}",
        ), &env).unwrap();
        assert_eq!(decode_pfid(&encode_pfid(&b4_never).unwrap()).unwrap(), b4_never);
        let be = lower_bridged_single_output(&b4_never).unwrap();
        let mut rt = BlindRuntime::new(&be.pids).unwrap();
        let term = BTerm::app(BTerm::from_expr(&be.expr, 1).unwrap(), BTerm::Nat(BigUint::from(10u32)));
        assert_eq!(eval_bterm_status_with_runtime(term, &mut rt, EvalBudget::default()).unwrap().1, EvalStatus::NonTerminating);
    }

    #[test]
    fn general_while_gcd_uses_single_call_cps_divmod() {
        let mut env = CompiledEnv::default();
        let divmod = parse_blind_program(
            "program $divmod(n, d) {\n 0=[q, rem]\n 1=[one, go]\n (n||rem, t)\n [t|go\n  (rem, d||u)\n  (one||ok, one_bak)\n  (one_bak||one)\n  (ok|d|trash)\n  (u|d|rem, d_add)\n  (u||d)\n  (d_add||d)\n  (go||trash)\n  (ok||go, q)\n ]\n}",
            1,
        ).unwrap();
        env.blind_progs.insert("$divmod".into(), divmod);
        let gcd = compile_func_def(&func_from(
            "function $gcd(x, y) {\n a, b = loop(x, y) while (b) {\n  q, r = $divmod(a, b)\n  return b, r\n }\n return a\n}",
        ), &env).unwrap();
        assert_eq!(decode_pfid(&encode_pfid(&gcd).unwrap()).unwrap(), gcd);
        // Verify PID 0 ($divmod) appears exactly ONCE in the compiled loop assign (single-call CPS continuation).
        let pid_refs = gcd.func.assigns[0].nodes.iter().filter(|n| n.kind == NodeKind::Var(0)).count();
        assert_eq!(pid_refs, 1);
        let (out, stats) = eval_bridged_func(
            &gcd, &[BTerm::Nat(BigUint::from(48u32)), BTerm::Nat(BigUint::from(18u32))], EvalBudget::default(),
        ).unwrap();
        assert_eq!((&out[0], stats.blind_calls), (&BTerm::Nat(BigUint::from(6u32)), 3));
    }

    #[test]
    fn conditional_for1_while_has_zero_y_and_sound_hoisting() {
        let mut env = CompiledEnv::default();
        let five = parse_blind_program("program $five() {\n 0=[r]\n 5=[c]\n (c||r)\n}", 1).unwrap();
        env.blind_progs.insert("$five".into(), five);
        let swap = compile_func_def(&func_from(
            "function $swap_if(a, b, cond) {\n a, b = loop(a, b) for (1) while (cond) {\n  return b, a\n }\n return a, b\n}",
        ), &env).unwrap();
        assert_eq!(decode_pfid(&encode_pfid(&swap).unwrap()).unwrap(), swap);
        assert!(swap.func.assigns.iter().all(|a| !contains_curry_y(a, 3)));
        let (swapped, _) = eval_bridged_func(
            &swap, &[BTerm::Nat(1u32.into()), BTerm::Nat(2u32.into()), BTerm::Nat(1u32.into())], EvalBudget::default(),
        ).unwrap();
        assert_eq!(swapped, vec![BTerm::Nat(2u32.into()), BTerm::Nat(1u32.into())]);
        let (kept, _) = eval_bridged_func(
            &swap, &[BTerm::Nat(1u32.into()), BTerm::Nat(2u32.into()), BTerm::Nat(0u32.into())], EvalBudget::default(),
        ).unwrap();
        assert_eq!(kept, vec![BTerm::Nat(1u32.into()), BTerm::Nat(2u32.into())]);

        // Soundness: 0-arg Blind program $five() and non-lambda $global referenced twice inside a conditional loop must NOT be eagerly hoisted.
        let five_g = compile_closed_expr(&parse_script("eval $five()").unwrap().stmts.into_iter().next().map(|s| match s { Stmt::Eval { expr, .. } => expr, _ => unreachable!() }).unwrap(), &env).unwrap();
        env.globals.insert("$five_val".into(), five_g);
        let cond_five = compile_func_def(&func_from(
            "function $cf(cond) {\n x, y = loop(0, 0) for (1) while (cond) {\n  return $five(), $five()\n }\n return x, y\n}",
        ), &env).unwrap();
        assert_eq!(cond_five.func.assigns.len(), 3); // tuple + x + y (NO hoisted $five assign!)
        let (res, st) = eval_bridged_func(&cond_five, &[BTerm::Nat(0u32.into())], EvalBudget::default()).unwrap();
        assert_eq!((res, st.blind_calls), (vec![BTerm::Nat(0u32.into()), BTerm::Nat(0u32.into())], 0));
        let cond_glob = compile_func_def(&func_from(
            "function $cg(cond) {\n x, y = loop(0, 0) for (1) while (cond) {\n  return $five_val, $five_val\n }\n return x, y\n}",
        ), &env).unwrap();
        assert_eq!(cond_glob.func.assigns.len(), 3); // NO hoisted $five_val!
        let (res_g, st_g) = eval_bridged_func(&cond_glob, &[BTerm::Nat(0u32.into())], EvalBudget::default()).unwrap();
        assert_eq!((res_g, st_g.blind_calls), (vec![BTerm::Nat(0u32.into()), BTerm::Nat(0u32.into())], 0));

        // Nested single-var functional loop: computes n * m via Church addition.
        let add = parse_blind_program("program $add(x, y) {\n 0=[r]\n (x||r)\n (y||r)\n}", 1).unwrap();
        env.blind_progs.insert("$add".into(), add);
        let nested = compile_func_def(&func_from(
            "function $nm(n, m) {\n acc = loop(0) for (n) {\n  acc = loop(acc) for (m) {\n   return $add(acc, 1)\n  }\n  return acc\n }\n return acc\n}",
        ), &env).unwrap();
        assert_eq!(decode_pfid(&encode_pfid(&nested).unwrap()).unwrap(), nested);
        let (out_nm, _) = eval_bridged_func(&nested, &[BTerm::Nat(3u32.into()), BTerm::Nat(4u32.into())], EvalBudget::default()).unwrap();
        assert_eq!(out_nm, vec![BTerm::Nat(12u32.into())]);

        // Reject LHS arity mismatch and standalone unbound loop.
        assert!(compile_func_def(&func_from("function $bad(n) {\n a = loop(0, 1) for (n) { return a, b }\n return a\n}"), &env).is_err());
        assert!(compile_closed_expr(&parse_script("eval loop(0) for (5) { return 0 }").unwrap().stmts.into_iter().next().map(|s| match s { Stmt::Eval { expr, .. } => expr, _ => unreachable!() }).unwrap(), &env).is_err());
    }
}
