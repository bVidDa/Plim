//! `.xd` functional parser, compiler (to `EID`/`FID`), and script runner for Pimp.

pub mod ast;
pub mod compile;
pub mod parser;
pub mod runtime;

pub use ast::{FuncDef, Script, Stmt, SurfaceExpr, XdError};
pub use compile::{compile_closed_expr, compile_func_def, CompiledEnv};
pub use parser::parse_script;
pub use runtime::{run_script, EvalOutput, EvaluatedValue, RunReport, SymbolSummary};

#[cfg(test)]
mod tests {
    use super::*;
    use num_bigint::BigUint;
    use pimp_eval::EvalBudget;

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
}
