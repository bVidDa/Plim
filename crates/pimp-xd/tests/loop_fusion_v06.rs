//! End-to-end `.xd` integration tests for Pimp-PLIM v0.6.0:
//! - Conditional `if` (`for (1) while (cond)`) inside `loop` (including Collatz step loop!)
//! - Nested `loop` inside `loop` (`for` inside `for`, `for..while` inside `for`)
//! - Surgical Tier-0B dispatch fix (`$add($mul(7, 7), 5)` vs `$fib_add_loop($add(5, 5))`)
//! - Exact compacted plan widths (`$fib_add_loop` == 3 regs / 3 ops, `$gcd` == 9 regs)
//! - `EvalSession` symbolic `Symbol::label()` output in `XdSession`.

use num_bigint::BigUint;
use pimp_eval::{EvalBudget, EvalStatus, FastBlindPlan};
use pimp_xd::{parse_script, run_script, RunOptions, XdSession};

fn big(n: u64) -> BigUint { BigUint::from(n) }

fn collatz_steps_ref(mut x: u64) -> u64 {
    let mut steps = 0;
    while x > 1 {
        if x.is_multiple_of(2) { x /= 2; } else { x = 3 * x + 1; }
        steps += 1;
    }
    steps
}

#[test]
fn conditional_if_inside_loop_collatz_fuses_to_single_blind_call() {
    let src = r#"
program $add(x, y) {
    0=[r]
    (x||r)
    (y||r)
}
program $sub(a, b) {
    0=[a]
    (a, b||)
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

function $collatz(n, limit) {
    x, steps, go = loop(n, 0, 1) for (limit) while (go) {
        gt1 = $sub(x, 1)
        x, steps, go = loop(x, steps, 0) for (1) while (gt1) {
            q, r = $divmod(x, 2)
            nx = loop(q) for (1) while (r) {
                return $add($mul(x, 3), 1)
            }
            return nx, $add(steps, 1), 1
        }
        return x, steps, go
    }
    return steps
}

eval $collatz(1, 100)
eval $collatz(6, 100)
eval $collatz(7, 100)
eval $collatz(27, 200)
"#;
    let script = parse_script(src).unwrap();
    let mut session = XdSession::default();
    let (_, outs) = session.exec_script(&script, RunOptions::default()).unwrap();
    assert!(session.fast_plans.contains_key("$collatz"), "$collatz must fuse into a FastBlindPlan");
    assert_eq!(outs.len(), 4);
    for (out, n) in outs.iter().zip([1u64, 6, 7, 27]) {
        assert_eq!(out.values[0].status, EvalStatus::NormalForm);
        assert_eq!(out.values[0].nat_value, Some(big(collatz_steps_ref(n))), "collatz({n})");
        assert!(out.stats.fused_blind_hit, "collatz({n}) must hit fused plan");
        assert_eq!(out.stats.blind_calls, 1, "collatz({n}) must execute in 1 Blind call");
    }
}

#[test]
fn nested_loops_for_and_for_while_fuse_to_single_blind_call() {
    let src = r#"
program $add(x, y) {
    0=[r]
    (x||r)
    (y||r)
}
program $sub(a, b) {
    0=[a]
    (a, b||)
}

function $nm(n, m) {
    acc = loop(0) for (n) {
        acc = loop(acc) for (m) {
            return $add(acc, 1)
        }
        return acc
    }
    return acc
}

function $tri_sum(n) {
    i, total = loop(0, 0) for (n) {
        ni = $add(i, 1)
        total = loop(total) for (ni) {
            return $add(total, 1)
        }
        return ni, total
    }
    return total
}

function $capped_nested(n, m, cap) {
    acc = loop(0) for (n) {
        rem = $sub(cap, acc)
        acc, rem = loop(acc, rem) for (m) while (rem) {
            return $add(acc, 1), $sub(rem, 1)
        }
        return acc
    }
    return acc
}

eval $nm(12, 15)
eval $tri_sum(10)
eval $capped_nested(5, 7, 20)
eval $capped_nested(5, 7, 50)
"#;
    let script = parse_script(src).unwrap();
    let mut session = XdSession::default();
    let (_, outs) = session.exec_script(&script, RunOptions::default()).unwrap();
    assert!(session.fast_plans.contains_key("$nm"));
    assert!(session.fast_plans.contains_key("$tri_sum"));
    assert!(session.fast_plans.contains_key("$capped_nested"));
    assert_eq!(outs.len(), 4);
    for (out, exp) in outs.iter().zip([180u64, 55, 20, 35]) {
        assert_eq!(out.values[0].status, EvalStatus::NormalForm);
        assert_eq!(out.values[0].nat_value, Some(big(exp)));
        assert!(out.stats.fused_blind_hit);
        assert_eq!(out.stats.blind_calls, 1);
    }
}

#[test]
fn tier0b_dispatch_preserves_straight_line_fusion_and_accelerates_loop_calls() {
    let src = r#"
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

eval $add($mul(7, 7), 5)
eval $fib_add_loop($add(5, 5))
eval $gcd($add(40, 8), $add(10, 8))
"#;
    let script = parse_script(src).unwrap();
    let mut session = XdSession::default();
    let (_, outs) = session.exec_script(&script, RunOptions::default()).unwrap();

    // Verify exact compacted widths in XdSession::fast_plans.
    let FastBlindPlan::Fused { ir: fib_ir, nodes: fib_nodes, .. } = &session.fast_plans["$fib_add_loop"] else {
        panic!("expected Fused $fib_add_loop");
    };
    assert_eq!((fib_ir.width, fib_nodes.len()), (3, 3));

    let FastBlindPlan::Fused { ir: gcd_ir, .. } = &session.fast_plans["$gcd"] else {
        panic!("expected Fused $gcd");
    };
    assert!(gcd_ir.width <= 12, "$gcd width was {}", gcd_ir.width);
    assert_eq!(gcd_ir.width, 9, "$gcd target width 9");

    // 1. Straight-line $add($mul(7, 7), 5) stays Tier-1 fused (1 Blind call total!).
    assert_eq!(outs[0].values[0].nat_value, Some(big(54)));
    assert!(outs[0].stats.fused_blind_hit);
    assert_eq!(outs[0].stats.blind_calls, 1);

    // 2. Loop call $fib_add_loop($add(5, 5)) hits Tier-0B directly (returns 55, fused_blind_hit == true!).
    assert_eq!(outs[1].values[0].nat_value, Some(big(55)));
    assert!(outs[1].stats.fused_blind_hit);

    // 3. While loop $gcd($add(40, 8), $add(10, 8)) hits Tier-0B directly (returns 6, fused_blind_hit == true!).
    assert_eq!(outs[2].values[0].nat_value, Some(big(6)));
    assert!(outs[2].stats.fused_blind_hit);
}

#[test]
fn pure_symbolic_tower_formats_symbol_label_in_xd_session() {
    let src = r#"
function $pow(base, exp) = exp(base)
function $tet2(n) = n(x => $pow(2, x), 2)
eval $tet2(4)
"#;
    let script = parse_script(src).unwrap();
    let budget = EvalBudget { max_nat_expand: 2, max_pow_bits: 1024, ..EvalBudget::default() };
    let rep = run_script(&script, budget).unwrap();
    assert_eq!(rep.outputs.len(), 1);
    let val = &rep.outputs[0].values[0];
    assert_eq!(val.status, EvalStatus::NormalForm);
    assert!(val.formatted.contains("2^"), "expected Symbol::label() formatting, got '{}'", val.formatted);
}
