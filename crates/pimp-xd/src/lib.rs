//! Unified Pimp + Blind `.xd` parser, compiler (to `PEID`/`PFID`/`EID`/`FID`),
//! sandboxed import loader, and dual-engine (`Limb` + `Blind::Pool`) script runner.

pub mod ast;
pub mod blind_prog;
pub mod compile;
pub mod imports;
pub mod parser;
pub mod runtime;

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
    RunReport, SymbolKind, SymbolSummary,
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
        assert_eq!(out.stats.blind_calls, 1);
        assert_eq!(out.stats.blind_tn_calls, 1);
        assert_eq!(out.stats.total_logical_steps, BigUint::from(1600u32));
    }
}
