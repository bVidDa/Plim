//! Unified Pimp + Blind `.xd` parser, compiler (to `PEID`/`PFID`/`EID`/`FID`),
//! sandboxed import loader, and dual-engine (`Limb` + `Blind::Pool`) script runner.

pub mod ast;
pub mod blind_prog;
pub mod compile;
pub mod imports;
pub mod parser;
pub mod runtime;
mod runtime_helpers;

pub use ast::{AssignStmt, FuncDef, Script, Stmt, SurfaceExpr, XdError};
pub use blind_prog::{parse_blind_program, CompiledBlindProgram};
pub use compile::{
    compile_closed_expr, compile_func_def, lower_bridged_single_output, CompiledEnv,
};
#[cfg(not(target_arch = "wasm32"))]
pub use imports::load_script_with_imports;
pub use imports::validate_import_rel_path;
pub use parser::parse_script;
#[cfg(not(target_arch = "wasm32"))]
pub use runtime::run_script_file;
pub use runtime::{
    run_script, run_script_with_options, DualEngineStats, EvalOutput, EvaluatedValue, RunOptions,
    RunReport, SymbolKind, SymbolSummary, XdSession,
};

#[cfg(test)]
mod tests {
    use super::*;
    use num_bigint::BigUint;
    use pimp_eval::EvalBudget;

    fn fib_exact(n: usize) -> BigUint {
        let mut a = BigUint::from(0u32);
        let mut b = BigUint::from(1u32);
        for _ in 0..n {
            let next = &a + &b;
            a = b;
            b = next;
        }
        a
    }

    #[test]
    fn prelude_church_arithmetic_and_multi_output() {
        let src = r#"
# Pure functional Church arithmetic — ZERO built-in operators!
function $succ(n, f, x) = f(n(f, x))

function $add(a, b, f, x) {
    r = b(f, x)
    return a(f, r)
}

function $mul(a, b, f) = a(b(f))

function $pow(base, exp) = exp(base)

function $demo(x, y) {
    a = $add(x, 1)
    b = $mul(a, y)
    return a, b
}

eval $add(100000000000000000000, 234567890123456789012)
eval $mul(1000000000000, 999999999999)
eval $pow(2, 10)
eval $demo(6, 7)
eval $demo(6, 7).1
"#;
        let script = parse_script(src).unwrap();
        let report = run_script(&script, EvalBudget::default()).unwrap();
        assert_eq!(report.outputs.len(), 5);
        assert_eq!(
            report.outputs[0].values[0].nat_value,
            Some("334567890123456789012".parse::<BigUint>().unwrap())
        );
        assert_eq!(
            report.outputs[1].values[0].nat_value,
            Some("999999999999000000000000".parse::<BigUint>().unwrap())
        );
        assert_eq!(
            report.outputs[2].values[0].nat_value,
            Some(BigUint::from(1024u32))
        );
        assert_eq!(report.outputs[3].values.len(), 2);
        assert_eq!(
            report.outputs[3].values[0].nat_value,
            Some(BigUint::from(7u32))
        );
        assert_eq!(
            report.outputs[3].values[1].nat_value,
            Some(BigUint::from(49u32))
        );
        assert_eq!(
            report.outputs[4].values[0].nat_value,
            Some(BigUint::from(49u32))
        );
    }

    #[test]
    fn shared_helper_does_not_explode_tree() {
        let src = r#"
function $id(x) = x
function $use3(x) {
    a = $id(x)
    b = $id(a)
    return $id(b)
}
eval $use3(42)
"#;
        let script = parse_script(src).unwrap();
        let report = run_script(&script, EvalBudget::default()).unwrap();
        // $id is used 3 times inside $use3, so compiler binds it once as a leading shared assign.
        let use3_sym = report.symbols.iter().find(|s| s.name == "$use3").unwrap();
        assert_eq!(use3_sym.assigns, 3); // 1 shared `$id` + 2 user assigns (`a`, `b`)
        assert_eq!(
            report.outputs[0].values[0].nat_value,
            Some(BigUint::from(42u32))
        );
    }

    #[test]
    fn unified_blind_program_and_pimp_function_execution() {
        let src = r#"
program $add(x, y) {
    0=[r]
    (x||r)
    (y||r)
}

function $inc(x) = $add(x, 1)

eval $inc(41)
"#;
        let script = parse_script(src).unwrap();
        let report = run_script(&script, EvalBudget::default()).unwrap();
        assert_eq!(report.symbols.len(), 2);
        assert_eq!(report.symbols[0].kind, SymbolKind::Program);
        assert_eq!(report.symbols[0].pids.len(), 1);
        assert_eq!(report.symbols[1].kind, SymbolKind::Function);
        assert!(report.symbols[1].pfid.is_some());
        assert!(report.symbols[1].peid.is_some());
        assert!(report.symbols[1].fid.is_none());

        assert_eq!(report.outputs.len(), 1);
        let out = &report.outputs[0];
        assert_eq!(out.values[0].nat_value, Some(BigUint::from(42u32)));
        assert_eq!(out.stats.blind_calls, 1);
        assert_eq!(out.stats.blind_t1_calls, 1);
        assert_eq!(out.stats.blind_tn_calls, 0);
        assert_eq!(out.stats.total_logical_steps, BigUint::from(1u32));
    }

    #[test]
    fn higher_order_fib_step_erased_and_accelerated() {
        let src = r#"
program $fib(a, b, t) {
    0=[a, b, t]
    (a||b, t)
    (b||a)
    (t||b)
}

function $mul(a, b, f) = a(b(f))
function $twice(f, x) = f(f(x))

eval $mul(100, 4)($twice($twice($step_of($fib))), $tuple(0, 1, 0))
"#;
        let script = parse_script(src).unwrap();
        let report = run_script(&script, EvalBudget::default()).unwrap();
        assert_eq!(report.outputs.len(), 1);
        let out = &report.outputs[0];
        assert_eq!(out.values.len(), 3);
        assert_eq!(out.values[0].nat_value, Some(fib_exact(1600)));
        assert_eq!(out.values[1].nat_value, Some(fib_exact(1599)));
        assert_eq!(out.values[2].nat_value, Some(BigUint::from(0u32)));
        assert!(out.stats.limb_steps > 0);
        assert!(out.stats.fused_blind_hit);
        assert_eq!(out.stats.blind_calls, 1);
        assert_eq!(out.stats.blind_tn_calls, 1);
        assert_eq!(out.stats.total_logical_steps, BigUint::from(1600u32));
    }

    #[test]
    fn xd_session_three_tier_dispatch_and_compile_to_pid() {
        let defs = parse_script(
            r#"
program $add(x, y) {
    0=[r]
    (x||r)
    (y||r)
}
program $mul(x, y) {
    0=[r]
    [x (y||r, t) (t||y)]
}
program $divmod(n, d) {
    0=[q, rem]
    1=[one, go]
    (n||rem, t)
    [t|go
        (rem, d||u)
        (one||ok, one_bak)
        (one_bak||one)
        (ok|d|trash)
        (u|d|rem, d_add)
        (u||d)
        (d_add||d)
        (go||trash)
        (ok||go, q)
    ]
}

function $twice(f, x) = f(f(x))
function $poly(x, y) = $add($mul(x, x), y)
function $qr_plus_one(a, b) {
    q, r = $divmod(a, b)
    return $add(q, 1), r
}
function $omega() = (x => x(x))(x => x(x))
"#,
        )
        .unwrap();

        let mut session = XdSession::default();
        let opts = RunOptions::default();
        let (syms, outs) = session.exec_script(&defs, opts).unwrap();
        assert_eq!(syms.len(), 7);
        assert!(outs.is_empty());

        // Pre-compiled FastBlindPlans cached for fusible functions, absent for pure/HO functions.
        assert!(session.fast_plans.contains_key("$poly"));
        assert!(session.fast_plans.contains_key("$qr_plus_one"));
        assert!(!session.fast_plans.contains_key("$twice"));

        // compile_function_to_pid: direct for $program, lazy for fused $function, None for HO/pure.
        assert_eq!(
            session.compile_function_to_pid("$add").unwrap(),
            Some(session.env.blind_progs["$add"].pid.clone())
        );
        assert!(session.compile_function_to_pid("$poly").unwrap().is_some());
        assert!(session.compile_function_to_pid("$qr_plus_one").unwrap().is_some());
        assert_eq!(session.compile_function_to_pid("$twice").unwrap(), None);

        // Reuse the same warm XdSession for multi-tier evaluations.
        let evals = parse_script(
            r#"
eval $omega()
eval $poly(7, 5)
eval $qr_plus_one(43, 5)
eval $divmod(43, 5)
eval $add($mul(7, 7), 5)
eval $twice(v => $add(v, 1), 40)
"#,
        )
        .unwrap();
        let (_, res) = session.exec_script(&evals, opts).unwrap();
        assert_eq!(res.len(), 6);

        // Tier 0A: pure cycle caught in O(1) with NonTerminating, zero Blind calls.
        assert_eq!(res[0].values[0].status, pimp_eval::EvalStatus::NonTerminating);
        assert_eq!(res[0].stats.blind_calls, 0);
        assert!(!res[0].stats.fused_blind_hit);

        // Tier 0B: direct call to cached FastBlindPlan ($poly, $qr_plus_one, $divmod).
        assert_eq!(res[1].values[0].nat_value, Some(BigUint::from(54u32)));
        assert!(res[1].stats.fused_blind_hit && res[1].stats.blind_calls == 1);

        assert_eq!(res[2].values.len(), 2);
        assert_eq!(res[2].values[0].nat_value, Some(BigUint::from(9u32)));
        assert_eq!(res[2].values[1].nat_value, Some(BigUint::from(3u32)));
        assert!(res[2].stats.fused_blind_hit && res[2].stats.blind_calls == 1);

        assert_eq!(res[3].values.len(), 2);
        assert_eq!(res[3].values[0].nat_value, Some(BigUint::from(8u32)));
        assert_eq!(res[3].values[1].nat_value, Some(BigUint::from(3u32)));
        assert!(res[3].stats.fused_blind_hit && res[3].stats.blind_calls == 1);

        // Tier 1: closed bridged expression fused into 1 Pool::evaluate call.
        assert_eq!(res[4].values[0].nat_value, Some(BigUint::from(54u32)));
        assert!(res[4].stats.fused_blind_hit && res[4].stats.blind_calls == 1);

        // Tier 1: higher-order combinator erased by warm Limb + fused into 1 Pool::evaluate call.
        assert_eq!(res[5].values[0].nat_value, Some(BigUint::from(42u32)));
        assert!(res[5].stats.fused_blind_hit && res[5].stats.blind_calls == 1);
    }

    #[test]
    fn xd_session_tier2_while_loop_gcd_and_non_terminating_status() {
        let src = r#"
program $divmod(n, d) {
    0=[q, rem]
    1=[one, go]
    (n||rem, t)
    [t|go
        (rem, d||u)
        (one||ok, one_bak)
        (one_bak||one)
        (ok|d|trash)
        (u|d|rem, d_add)
        (u||d)
        (d_add||d)
        (go||trash)
        (ok||go, q)
    ]
}
program $countdown(c, one, tmp, done) {
    0=[c, one, tmp, done]
    (c, one||tmp)
    (tmp||one)
    (one||tmp)
    (tmp||one, done)
}

program $add(x, y) {
    0=[r]
    (x||r)
    (y||r)
}

function $fib_add_loop(n) {
    a, b = loop(0, 1) for (n) {
        s = $add(a, b)
        return b, s
    }
    return a
}

function $gcd(x, y) {
    a, b = loop(x, y) while (b) {
        q, r = $divmod(a, b)
        return b, r
    }
    return a
}

function $never_halts(n) {
    c, one, tmp, done = loop(n, 1, 0, 0) while (one) {
        c1, one1, tmp1, done1 = $countdown(c, one, tmp, done)
        return c1, one1, tmp1, done1
    }
    return done
}

eval $gcd(48, 18)
eval $never_halts(500000000000)
eval $fib_add_loop(100)
"#;
        let script = parse_script(src).unwrap();
        let report = run_script(&script, EvalBudget::default()).unwrap();
        assert_eq!(report.outputs.len(), 3);
        assert_eq!(report.outputs[0].values[0].status, pimp_eval::EvalStatus::NormalForm);
        assert_eq!(report.outputs[0].values[0].nat_value, Some(BigUint::from(6u32)));
        assert!(report.outputs[0].stats.fused_blind_hit && report.outputs[0].stats.blind_calls == 1);
        assert_eq!(report.outputs[1].values[0].status, pimp_eval::EvalStatus::NonTerminating);
        assert_eq!(report.outputs[1].values[0].nat_value, None);
        assert!(report.outputs[1].stats.fused_blind_hit && report.outputs[1].stats.blind_calls == 1);
        assert_eq!(report.outputs[2].values[0].status, pimp_eval::EvalStatus::NormalForm);
        assert_eq!(
            report.outputs[2].values[0].nat_value,
            Some("354224848179261915075".parse::<BigUint>().unwrap())
        );
        assert!(report.outputs[2].stats.fused_blind_hit && report.outputs[2].stats.blind_calls == 1);
        assert_eq!(report.outputs[2].stats.blind_tn_calls, 1);
    }
}
