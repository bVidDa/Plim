//! Integration tests for Pimp-PLIM v0.6.0 loop width compaction, Blind v3.0.2 passes,
//! `EvalSession` `ExpandLimit` symbolic escalation, `pool.prove_never`, and `church_blind`.

use blind_codec::{encode as blind_encode, Limits as BlindLimits, Node as BNode, Row};
use blind_ir::{lower_tree, RegionIr};
use num_bigint::BigUint;
use pimp_codec::{peid_to_limb_nodes, BridgedExpr, Expr, Func, NatToLimb, Node, NodeKind};
use pimp_eval::{
    bterm_to_expr, default_pool, eval_fast_plan, eval_fast_plan_status, prove_blind_stop,
    try_eval_compiled_church, try_fuse_func_to_plan, BTerm, BlindStats, EvalBudget, EvalSession,
    EvalStatus, FastBlindPlan, ProveVerdict, StepSpec, Symbol, DEFAULT_UNBOUNDED_HORIZON,
};
use std::sync::Arc;

fn ord(s: &[u32], g: &[u32], t: &[u32]) -> BNode { BNode::Ordinary(Row::new(s, g, t)) }
fn call(t: u32, g: &[u32], body: Vec<BNode>) -> BNode { BNode::Call { header: Row::new(&[t][..], g, &[][..]), body } }
fn big(n: u64) -> BigUint { BigUint::from(n) }
fn nat(n: u64) -> BTerm { BTerm::Nat(big(n)) }
fn app(l: BTerm, r: BTerm) -> BTerm { BTerm::app(l, r) }
fn lam(b: BTerm) -> BTerm { BTerm::lam(b) }
fn v(i: u32) -> BTerm { BTerm::Var(i) }
fn proj(w: usize, o: usize) -> BTerm { (0..w).fold(v((w - 1 - o) as u32), |t, _| lam(t)) }
fn tup(els: Vec<BTerm>) -> BTerm { lam(els.into_iter().fold(v(0), |a, e| app(a, e.shift(1, 0)))) }
fn y_comb() -> BTerm { let h = lam(app(v(1), app(v(0), v(0)))); lam(app(h.clone(), h)) }
fn cpid(p: usize, args: Vec<BTerm>) -> BTerm { args.into_iter().fold(BTerm::Pid(p), app) }
fn open(t: BTerm, p: usize, ctx: usize) -> Expr {
    let mut e = bterm_to_expr(&(0..ctx).fold(t, |a, _| lam(a)), p).unwrap();
    e.nodes[0].k -= ctx as u64;
    e
}
fn add_fn(p: usize) -> BTerm { lam(lam(app(cpid(p, vec![v(1), nat(0), v(0)]), proj(3, 1)))) }
fn divmod_raw(p: usize, n: BTerm, d: BTerm) -> BTerm {
    cpid(p, vec![n, nat(0), nat(0), nat(1), d, nat(0), nat(1), nat(0), nat(0), nat(0), nat(0), nat(0)])
}
fn ir_add() -> Arc<RegionIr> { lower_tree(&[ord(&[0], &[], &[1]), ord(&[2], &[], &[1])]).unwrap() }
fn ir_divmod() -> Arc<RegionIr> {
    lower_tree(&[
        ord(&[0], &[], &[1, 2]),
        call(2, &[3], vec![
            ord(&[1, 4], &[], &[5]), ord(&[6], &[], &[7, 8]), ord(&[8], &[], &[6]),
            ord(&[7], &[4], &[9]), ord(&[5], &[4], &[1, 10]), ord(&[5], &[], &[4]),
            ord(&[10], &[], &[4]), ord(&[3], &[], &[9]), ord(&[7], &[], &[3, 11]),
        ]),
    ]).unwrap()
}
fn count_ops(nodes: &[BNode]) -> usize {
    nodes.iter().map(|n| match n { BNode::Ordinary(_) => 1, BNode::Call { body, .. } => 1 + count_ops(body) }).sum()
}

#[test]
fn fib_add_loop_compacts_to_3_regs_3_ops_and_single_blind_call() {
    let (irs, mut pool) = (vec![ir_add()], default_pool());
    let step = lam(app(v(0), lam(lam(app(lam(tup(vec![v(1), v(0)])), app(app(add_fn(0), v(1)), v(0)))))));
    let func = Func {
        arity: 1,
        assigns: vec![
            open(app(app(v(0), step), tup(vec![nat(0), nat(1)])), 1, 1),
            open(app(v(0), proj(2, 0)), 1, 2),
            open(app(v(1), proj(2, 1)), 1, 3),
        ],
        returns: vec![open(v(1), 1, 4)],
    };
    let plan = try_fuse_func_to_plan(&func, 1, &irs).unwrap();
    let FastBlindPlan::Fused { ir, nodes, steps, stop_var, .. } = &plan else { panic!("expected Fused") };
    assert_eq!((*steps == StepSpec::Param(0), *stop_var), (true, None));
    assert_eq!(ir.width, 3, "expected $fib_add_loop width == 3, got {} (nodes={nodes:?})", ir.width);
    assert_eq!(nodes.len(), 3, "expected $fib_add_loop ops == 3, got {} (nodes={nodes:?})", nodes.len());

    for (n, exp) in [(0u64, 0u64), (1, 1), (10, 55), (50, 12_586_269_025)] {
        let mut st = BlindStats::default();
        assert_eq!(eval_fast_plan(&plan, &[big(n)], &mut pool, &mut st).unwrap(), vec![big(exp)]);
        if n > 0 {
            assert_eq!(st.blind_calls, 1);
            assert_eq!(st.blind_tn_calls, u64::from(n > 1));
        }
    }
    let (mut st1k, mut sm) = (BlindStats::default(), BlindStats::default());
    assert_eq!((eval_fast_plan(&plan, &[big(1000)], &mut pool, &mut st1k).unwrap()[0].to_string().len(), st1k.blind_calls, st1k.blind_tn_calls), (209, 1, 1));
    let mp = try_fuse_func_to_plan(&Func { arity: 2, assigns: vec![open(app(app(v(1), lam(app(app(add_fn(0), v(0)), v(1)))), nat(0)), 1, 2)], returns: vec![open(v(0), 1, 3)] }, 1, &irs).unwrap();
    assert_eq!((eval_fast_plan(&mp, &[big(12345), big(6789)], &mut pool, &mut sm).unwrap(), sm.blind_calls, sm.blind_tn_calls), (vec![big(12345 * 6789)], 1, 1));
}

#[test]
fn gcd_compacts_to_at_most_12_regs_target_9_and_single_blind_call() {
    let (irs, mut pool) = (vec![ir_divmod()], default_pool());
    let step = lam(app(v(0), lam(lam(app(divmod_raw(0, v(1), v(0)), (0..12).fold(tup(vec![v(12), v(10)]), |t, _| lam(t)))))));
    let rec = lam(lam(app(app(app(v(0), proj(2, 1)), lam(app(v(2), app(step.shift(3, 0), v(1))))), v(0))));
    let func = Func {
        arity: 2,
        assigns: vec![
            open(app(app(y_comb(), rec), tup(vec![v(1), v(0)])), 1, 2),
            open(app(v(0), proj(2, 0)), 1, 3),
            open(app(v(1), proj(2, 1)), 1, 4),
        ],
        returns: vec![open(v(1), 1, 5)],
    };
    let plan = try_fuse_func_to_plan(&func, 1, &irs).unwrap();
    let FastBlindPlan::Fused { ir, nodes, steps, stop_var, .. } = &plan else { panic!("expected Fused") };
    assert_eq!(*steps, StepSpec::Unbounded);
    assert!(stop_var.is_some());
    eprintln!("$gcd compacted: width={}, total_ops={}", ir.width, count_ops(nodes));
    assert!(ir.width <= 12, "expected $gcd width <= 12, got {}", ir.width);
    assert_eq!(ir.width, 9, "expected $gcd to hit exact target width == 9, got {}", ir.width);

    for ((a, b), (exp, calls)) in [((48, 18), (6, 1)), ((48, 0), (48, 0)), ((0, 18), (18, 1)), ((1071, 462), (21, 1))] {
        let mut st = BlindStats::default();
        assert_eq!(eval_fast_plan(&plan, &[big(a), big(b)], &mut pool, &mut st).unwrap(), vec![big(exp)]);
        assert_eq!(st.blind_calls, calls, "gcd({a}, {b}) blind_calls");
    }
}

#[test]
fn cyclic_swap_single_temp_and_unmentioned_regs_share_zero_pin() {
    let (irs, mut pool) = (vec![ir_add()], default_pool());
    // Pure swap loop on 2 state vars: requires 1 cycle-breaking temp -> width == 3!
    let swap_step = lam(app(v(0), lam(lam(tup(vec![v(0), v(1)])))));
    let swap_func = Func {
        arity: 3,
        assigns: vec![
            open(app(app(v(2), swap_step), tup(vec![v(1), v(0)])), 1, 3),
            open(app(v(0), proj(2, 0)), 1, 4),
            open(app(v(1), proj(2, 1)), 1, 5),
        ],
        returns: vec![open(v(1), 1, 6), open(v(0), 1, 6)],
    };
    let plan = try_fuse_func_to_plan(&swap_func, 1, &irs).unwrap();
    let FastBlindPlan::Fused { ir, .. } = &plan else { panic!("expected Fused") };
    assert_eq!(ir.width, 3, "pure 2-var swap should use 1 temp -> width 3");
    let mut st = BlindStats::default();
    assert_eq!(eval_fast_plan(&plan, &[big(3), big(10), big(20)], &mut pool, &mut st).unwrap(), vec![big(20), big(10)]);
    assert_eq!(eval_fast_plan(&plan, &[big(4), big(10), big(20)], &mut pool, &mut st).unwrap(), vec![big(10), big(20)]);

    // Identity 3-state loop: all 3 state vars unmentioned -> single shared zero_pin -> width == 4 (not 6)!
    let id_step = lam(app(v(0), lam(lam(lam(tup(vec![v(2), v(1), v(0)]))))));
    let id_func = Func {
        arity: 4,
        assigns: vec![open(app(app(v(3), id_step), tup(vec![v(2), v(1), v(0)])), 1, 4)],
        returns: vec![
            open(app(v(0), proj(3, 0)), 1, 5),
            open(app(v(0), proj(3, 1)), 1, 5),
            open(app(v(0), proj(3, 2)), 1, 5),
        ],
    };
    let id_plan = try_fuse_func_to_plan(&id_func, 1, &irs).unwrap();
    let FastBlindPlan::Fused { ir: id_ir, .. } = &id_plan else { panic!("expected Fused") };
    assert_eq!(id_ir.width, 4, "3 unmentioned state regs should share 1 zero_pin -> width 4");
    assert_eq!(eval_fast_plan(&id_plan, &[big(7), big(11), big(13), big(17)], &mut pool, &mut st).unwrap(), vec![big(11), big(13), big(17)]);
}

#[test]
fn expand_limit_escalates_to_symbol_and_prove_never_uses_pool_atlas() {
    // 1a. ((5 (λn. n 2)) 2) now folds directly in FastDag to SymNat::Tetrate (2^^6, mod 1000 == 736)!
    let mut session = EvalSession::default();
    let tower5 = Expr {
        nodes: vec![
            Node { k: 0, kind: NodeKind::App { right: 6 } },
            Node { k: 0, kind: NodeKind::App { right: 3 } },
            Node { k: 0, kind: NodeKind::Nat(big(5)) },
            Node { k: 1, kind: NodeKind::App { right: 5 } },
            Node { k: 0, kind: NodeKind::Var(0) },
            Node { k: 0, kind: NodeKind::Nat(big(2)) },
            Node { k: 0, kind: NodeKind::Nat(big(2)) },
        ],
    };
    let tiny_budget = EvalBudget { max_nat_expand: 2, max_pow_bits: 1024, ..EvalBudget::default() };
    let res = session.eval_expr_fast(&tower5, 0, tiny_budget);
    assert_eq!(res.status, EvalStatus::NormalForm);
    assert_eq!(res.sym_nat.as_ref().map(|s| s.modulo(1_000)), Some(736));

    // 1b. Non-Nat-leaf Church 2 iterated 2^10000 times: (10000 2) (λv0 v1. v0 (v0 v1)) = 2^(2^10000)
    // hits DagStatus::ExpandLimit (symbolic k.pred() == None) and escalates to Limb Symbol!
    let church2_tower = Expr {
        nodes: vec![
            Node { k: 0, kind: NodeKind::App { right: 4 } },
            Node { k: 0, kind: NodeKind::App { right: 3 } },
            Node { k: 0, kind: NodeKind::Nat(big(10_000)) },
            Node { k: 0, kind: NodeKind::Nat(big(2)) },
            Node { k: 2, kind: NodeKind::App { right: 6 } },
            Node { k: 0, kind: NodeKind::Var(0) },
            Node { k: 0, kind: NodeKind::App { right: 8 } },
            Node { k: 0, kind: NodeKind::Var(0) },
            Node { k: 0, kind: NodeKind::Var(1) },
        ],
    };
    let sym_res = session.eval_expr_fast(&church2_tower, 0, tiny_budget);
    assert_eq!(sym_res.status, EvalStatus::NormalForm);
    assert!(sym_res.symbol.is_some(), "expected symbolic tower Symbol on ExpandLimit escalation");
    let lbl = sym_res.symbol.as_ref().map(Symbol::label).unwrap();
    assert!(lbl.contains("2^"), "unexpected tower label: {lbl}");

    // 2. pool.prove_never via prove_blind_stop (cached PhaseAtlas path on PID 16669).
    let mut pool = default_pool();
    for _ in 0..2 {
        let rep = prove_blind_stop(&big(16_669), &[big(1), big(1), big(0), big(0)], 1, &big(1_000_000), &mut pool).unwrap();
        assert_eq!(rep.verdict, ProveVerdict::NonTerminating);
        assert!(rep.cert_tag.is_some() && rep.lean_cert.is_some());
    }
}

#[test]
fn church_blind_rejects_eta_identity_and_handles_nested_calls() {
    let mut pool = default_pool();
    // $add PID: (0||2), (1||2)
    let (add_pid_nat, add_ord) = blind_encode(&[ord(&[0], &[], &[2]), ord(&[1], &[], &[2])], &BlindLimits::default()).unwrap();
    let add_pid = add_pid_nat.to_biguint();
    // Pure-beta rejection: passing I = λx. x instead of Church 1 = λf x. f x MUST return None!
    let w = 3usize;
    let mut nodes = vec![
        Node { k: 0, kind: NodeKind::App { right: 0 } },
        Node { k: 0, kind: NodeKind::App { right: 0 } },
        Node { k: 0, kind: NodeKind::App { right: 0 } },
        Node { k: 0, kind: NodeKind::App { right: 0 } },
        Node { k: 0, kind: NodeKind::Var(0) },
    ];
    let args = [Node { k: 1, kind: NodeKind::Var(1) }, Node { k: 0, kind: NodeKind::Nat(big(0)) }, Node { k: 0, kind: NodeKind::Nat(big(5)) }];
    for (i, &o) in add_ord.iter().enumerate() {
        let off = nodes.len();
        nodes[w - i].kind = NodeKind::App { right: off };
        nodes.push(args[o as usize].clone());
    }
    let out_idx = add_ord.iter().position(|&o| o == 2).unwrap();
    let po = nodes.len();
    nodes[0].kind = NodeKind::App { right: po };
    nodes.push(Node { k: w as u64, kind: NodeKind::Var(1 + out_idx as u64) });
    let be = BridgedExpr { pids: vec![add_pid], expr: Expr { nodes } };
    let eta_tape = peid_to_limb_nodes(&be, &mut NatToLimb::Unfold { max_nat: 64 }).unwrap();
    assert!(try_eval_compiled_church(&eta_tape, &mut pool).is_none(), "must reject η-contracted I");

    // Verify eval_fast_plan_status on Unbounded countdown still passes with compacted IR.
    let ir_cd = lower_tree(&[ord(&[0, 1], &[], &[2]), ord(&[2], &[], &[1]), ord(&[1], &[], &[2]), ord(&[2], &[], &[1, 3])]).unwrap();
    let rec = lam(lam(app(app(app(v(0), proj(4, 0)), lam(app(v(2), app(v(1), BTerm::Pid(0))))), v(0))));
    let cd_func = Func {
        arity: 1,
        assigns: vec![open(app(app(y_comb(), rec), tup(vec![v(0), nat(1), nat(0), nat(0)])), 1, 1), open(app(v(0), proj(4, 3)), 1, 2)],
        returns: vec![open(v(0), 1, 3)],
    };
    let cd_plan = try_fuse_func_to_plan(&cd_func, 1, &[ir_cd]).unwrap();
    let mut st = BlindStats::default();
    let (vals, status) = eval_fast_plan_status(&cd_plan, &[big(25)], &mut pool, &mut st, DEFAULT_UNBOUNDED_HORIZON).unwrap();
    assert_eq!((vals, status, st.blind_calls), (vec![big(25)], EvalStatus::NormalForm, 1));

    // Single-PID Rule B3 Collatz and Rule B4 non-terminating countdown.
    let ir_collatz = lower_tree(&[ord(&[0], &[1], &[2]), ord(&[2, 3], &[], &[1]), ord(&[0], &[3], &[2, 4]), ord(&[4], &[1, 2], &[0]), ord(&[1, 2], &[], &[0, 3])]).unwrap();
    let gstep = lam(app(app(app(v(0), proj(5, 2)), lam(app(v(1), BTerm::Pid(0)))), v(0)));
    let mut assigns = vec![open(app(app(v(0), gstep), tup(vec![nat(0), nat(1), v(1), nat(0), nat(0)])), 1, 2)];
    for i in 0..5 { assigns.push(open(app(v(i as u32), proj(5, i)), 1, 3 + i)); }
    let cplan = try_fuse_func_to_plan(&Func { arity: 2, assigns, returns: (0..5).map(|i| open(v((4 - i) as u32), 1, 8)).collect() }, 1, &[ir_collatz]).unwrap();
    let mut sc = BlindStats::default();
    assert_eq!(eval_fast_plan(&cplan, &[big(27), big(1_000_000_000_000)], &mut pool, &mut sc).unwrap(), vec![big(14), big(0), big(0), big(1), big(0)]);
    assert_eq!((sc.blind_calls, sc.blind_tn_calls, sc.total_logical_steps), (1, 1, big(14)));

    let ir_cd2 = lower_tree(&[ord(&[0, 1], &[], &[2]), ord(&[2], &[], &[1]), ord(&[1], &[], &[2]), ord(&[2], &[], &[1, 3])]).unwrap();
    let rec_never = lam(lam(app(app(app(v(0), proj(4, 1)), lam(app(v(2), app(v(1), BTerm::Pid(0))))), v(0))));
    let never_plan = try_fuse_func_to_plan(&Func { arity: 1, assigns: vec![open(app(app(y_comb(), rec_never), tup(vec![v(0), nat(1), nat(0), nat(0)])), 1, 1), open(app(v(0), proj(4, 3)), 1, 2)], returns: vec![open(v(0), 1, 3)] }, 1, &[ir_cd2]).unwrap();
    let mut sn = BlindStats::default();
    assert_eq!((eval_fast_plan_status(&never_plan, &[big(50)], &mut pool, &mut sn, DEFAULT_UNBOUNDED_HORIZON).unwrap().1, sn.blind_calls), (EvalStatus::NonTerminating, 1));
}
