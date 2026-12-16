//! Pimp v0.2.0 Speed & Exact Bit-for-Bit Parity Suites (Zero floats).
//!
//! - Suite A: Pure Functional (`Pimp::EvalSession` vs raw `Limb::Engine`).
//! - Suite B: Blind Home Turf (`FastBlindPlan` vs raw `Blind::Pool`, `blind_calls == 1`).
//! - Suite C: Bit-for-Bit `PID -> LID` & `PEID -> LID` Parity (`Limb == Blind`).

use blind_bigint::Nat as BlindNat;
use blind_codec::{
    decode as blind_decode, encode as blind_encode, Limits as BlindLimits, Node as BNode, Row,
};
use blind_core::{Pool, PoolConfig};
use blind_ir::{lower_tree, RegionIr};
use limb_codec::prelude::{decode_church, encode_church, is_valid_closed};
use limb_codec::{Limits as LimbLimits, Node as LNode, Rank, Status as LimbStatus};
use limb_eval::grammar::Budget as GrammarBudget;
use limb_eval::Engine as LimbEngine;
use num_bigint::BigUint;
use num_traits::One;
use pimp_codec::{
    decode_eid_u64_fast, limb_nodes_to_pimp, peid_to_lid, peid_to_limb_nodes, pid_to_lid,
    pid_to_limb_nodes, pimp_to_limb_nodes, BridgedExpr, Expr, Func, NatToLimb, NodeKind,
};
use pimp_eval::{
    bterm_as_nat, bterm_to_expr, compile_plan_to_pid, default_pool, eval_bridged_with_runtime,
    eval_fast_plan, eval_lid_symbolic, golf_pid, prove_blind_stop, prove_lid,
    try_fuse_expr_to_plan, try_fuse_func_to_plan, BTerm, BlindRuntime, BlindStats, EvalBudget,
    EvalSession, EvalStatus, FastBlindPlan, GolfMetric, ProveBackend, ProveVerdict, StepSpec, Term,
};
use std::sync::Arc;

fn big(n: u64) -> BigUint { BigUint::from(n) }
fn nat_b(n: u64) -> BTerm { BTerm::Nat(big(n)) }
fn ord(s: &[u32], g: &[u32], t: &[u32]) -> BNode { BNode::Ordinary(Row::new(s, g, t)) }
fn call_node(t: u32, g: &[u32], body: Vec<BNode>) -> BNode {
    BNode::Call { header: Row::new(&[t][..], g, &[][..]), body }
}
fn open_bterm(t: BTerm, num_pids: usize, ctx: usize) -> Expr {
    let wrapped = (0..ctx).fold(t, |acc, _| BTerm::lam(acc));
    let mut e = bterm_to_expr(&wrapped, num_pids).expect("valid BTerm");
    e.nodes[0].k -= ctx as u64;
    e
}
fn proj_b(w: usize, out: usize) -> BTerm {
    (0..w).fold(BTerm::Var((w - 1 - out) as u32), |acc, _| BTerm::lam(acc))
}
fn call_pid_b(pid: usize, args: Vec<BTerm>) -> BTerm {
    args.into_iter().fold(BTerm::Pid(pid), BTerm::app)
}
fn add_b(pid: usize, x: BTerm, y: BTerm) -> BTerm {
    BTerm::app(call_pid_b(pid, vec![x, nat_b(0), y]), proj_b(3, 1))
}
fn mul_b(pid: usize, x: BTerm, y: BTerm) -> BTerm {
    BTerm::app(call_pid_b(pid, vec![x, y, nat_b(0), nat_b(0)]), proj_b(4, 2))
}
fn divmod_b(pid: usize, n: BTerm, d: BTerm) -> BTerm {
    call_pid_b(
        pid,
        vec![
            n, nat_b(0), nat_b(0), nat_b(1), d, nat_b(0), nat_b(1), nat_b(0), nat_b(0), nat_b(0),
            nat_b(0), nat_b(0),
        ],
    )
}
fn encode_ast_pid(nodes: &[BNode]) -> BigUint {
    blind_encode(nodes, &BlindLimits::default()).expect("canonical AST encodes").0.to_biguint()
}

fn ast_dup() -> Vec<BNode> { vec![ord(&[0], &[], &[1, 2])] }
fn ast_add() -> Vec<BNode> { vec![ord(&[0], &[], &[1]), ord(&[2], &[], &[1])] }
fn ast_sub() -> Vec<BNode> { vec![ord(&[0, 1], &[], &[]), ord(&[0], &[], &[2])] }
fn ast_mul() -> Vec<BNode> {
    vec![call_node(0, &[], vec![ord(&[1], &[], &[2, 3]), ord(&[3], &[], &[1])])]
}
fn ast_fib() -> Vec<BNode> {
    vec![ord(&[0], &[], &[1]), ord(&[2], &[], &[0, 1]), ord(&[1], &[], &[2])]
}
fn ast_counter() -> Vec<BNode> {
    vec![ord(&[0], &[1], &[2, 3]), ord(&[3], &[1], &[0])]
}
fn ast_divmod() -> Vec<BNode> {
    vec![
        ord(&[0], &[], &[1, 2]),
        call_node(2, &[3], vec![
            ord(&[1, 4], &[], &[5]), ord(&[6], &[], &[7, 8]), ord(&[8], &[], &[6]),
            ord(&[7], &[4], &[9]), ord(&[5], &[4], &[1, 10]), ord(&[5], &[], &[4]),
            ord(&[10], &[], &[4]), ord(&[3], &[], &[9]), ord(&[7], &[], &[3, 11]),
        ]),
    ]
}

fn app_limb_closed(f: &[LNode], a: &[LNode]) -> Vec<LNode> {
    let off = 1 + f.len();
    let mut out = Vec::with_capacity(off + a.len());
    out.push(LNode::app(0, off));
    for &n in f {
        out.push(if n.is_app() { LNode::app(n.k, n.right + 1) } else { n });
    }
    for &n in a {
        out.push(if n.is_app() { LNode::app(n.k, n.right + off) } else { n });
    }
    out
}

fn eval_limb_church(engine: &mut LimbEngine, term: &[LNode]) -> BigUint {
    let mut out = Vec::new();
    let limits = LimbLimits { context: 0, steps: 2_000_000, nodes: 1_000_000 };
    let (status, _) = engine.normalize_tree(term, limits, &mut out).expect("normalize_tree");
    assert_eq!(status, LimbStatus::Normal, "compiled term failed to reach normal form");
    decode_church(&out).expect("normal form must be exact pure-beta Church numeral")
}

fn raw_eval(pool: &mut Pool, ir: &RegionIr, init: &[u64], steps: &BigUint) -> Vec<BigUint> {
    let regs: Vec<BlindNat> = init.iter().map(|&v| BlindNat::from(v)).collect();
    pool.evaluate(ir, &regs, &BlindNat::from_biguint(steps.clone()), None)
        .expect("raw Blind::Pool::evaluate must succeed")
        .values
        .into_iter()
        .map(|n| n.to_biguint())
        .collect()
}

// ============================================================================
// Suite A — Pure Functional (`Pimp::EvalSession` vs raw `Limb::Engine`)
// ============================================================================

#[test]
fn suite_a_lid_and_nat_free_parity() {
    let mut session = EvalSession::default();
    let mut raw_limb = LimbEngine::default();
    let lid_limits = LimbLimits { context: 0, steps: 1_000, nodes: 2_048 };

    // 1. Exact parity on LID 0..10_000 (EvalSession::eval_lid vs raw Limb::Engine::normalize).
    for id in 0u64..10_000 {
        let rank = Rank::from(id);
        assert_eq!(session.eval_lid(&rank, lid_limits), raw_limb.normalize(&rank, lid_limits), "LID {id}");
    }

    // 2. Exact parity on 3_000 Nat-free Exprs (EvalSession::eval_expr_fast vs raw normalize_tree).
    let budget = EvalBudget { max_steps: 1_000, max_nodes: 2_048, ..EvalBudget::default() };
    let (mut tested, mut eid, mut raw_out) = (0usize, 0u64, Vec::new());
    while tested < 3_000 {
        let expr = decode_eid_u64_fast(eid, 0).expect("valid EID");
        eid += 1;
        if expr.nodes.iter().any(|n| matches!(n.kind, NodeKind::Nat(_))) {
            continue;
        }
        let limb_in = pimp_to_limb_nodes(&expr, 0, &mut NatToLimb::Reject).expect("Nat-free");
        raw_out.clear();
        let (raw_status, raw_steps) = raw_limb.normalize_tree(&limb_in, lid_limits, &mut raw_out).expect("norm");
        let pimp_res = session.eval_expr_fast(&expr, 0, budget);
        match raw_status {
            LimbStatus::Normal => {
                assert_eq!((pimp_res.status, pimp_res.is_cycle, pimp_res.steps), (EvalStatus::NormalForm, false, raw_steps as usize));
                assert_eq!(pimp_res.expr.as_ref().unwrap(), &limb_nodes_to_pimp(&raw_out), "EID {}", eid - 1);
            }
            LimbStatus::Cycle => {
                assert!(pimp_res.is_cycle && pimp_res.steps == raw_steps as usize, "cycle EID {}", eid - 1);
            }
            LimbStatus::Steps | LimbStatus::Nodes => {
                assert!(
                    pimp_res.is_cycle || matches!(pimp_res.status, EvalStatus::NormalForm | EvalStatus::StepLimit | EvalStatus::NodeLimit),
                    "unexpected status at EID {}: {:?}", eid - 1, pimp_res.status
                );
            }
        }
        tested += 1;
    }
    assert_eq!(tested, 3_000);

    // 3. Symbolic tower parity on LID(49893849) (mod_7 == 2, mod_1000 == 936).
    let tower_id = 49_893_849u64;
    let pimp_sym = eval_lid_symbolic(&big(tower_id), 8_192, 65_536).expect("LID 49893849");
    assert!(pimp_sym.is_church && (pimp_sym.mod_7, pimp_sym.mod_1000) == (Some(2), Some(936)));
    assert!(!pimp_sym.size_rank.is_empty());
    let mut tower_nodes = Vec::new();
    Rank::from(tower_id).decode(0, &mut tower_nodes).expect("decode tower LID");
    let (raw_sym, _) = raw_limb.symbolic_tree(&tower_nodes, GrammarBudget { work: 8_192, bits: 65_536 }).expect("raw sym");
    assert!(raw_sym.is_church());
    assert_eq!(raw_sym.count().modulo(7).map(u64::from), pimp_sym.mod_7);
    assert_eq!(raw_sym.count().modulo(1000).map(u64::from), pimp_sym.mod_1000);
    let tower_res = session.eval_expr_fast(
        &limb_nodes_to_pimp(&tower_nodes), 0, EvalBudget { max_steps: 256, max_nodes: 256, ..budget },
    );
    assert_eq!((tower_res.status, tower_res.is_cycle), (EvalStatus::NormalForm, false));

    // 4. Giant Church 10^50 $add / $mul via EvalSession (exact O(1) symbolic Nat arithmetic).
    let lam = |b: Term| Term::Lam(Box::new(b));
    let app = |f: Term, x: Term| Term::App(Box::new(f), Box::new(x));
    let add_term = lam(lam(lam(lam(app(app(Term::Var(3), Term::Var(1)), app(app(Term::Var(2), Term::Var(1)), Term::Var(0)))))));
    let mul_term = lam(lam(lam(app(Term::Var(2), app(Term::Var(1), Term::Var(0))))));
    let ten_50 = BigUint::from(10u32).pow(50);
    let b_50 = &ten_50 * 3u32 + 987_654_321u64;
    let sum_expr = app(app(add_term, Term::Nat(ten_50.clone())), Term::Nat(b_50.clone())).to_expr(0).unwrap();
    let prod_expr = app(app(mul_term, Term::Nat(ten_50.clone())), Term::Nat(b_50.clone())).to_expr(0).unwrap();
    let def_b = EvalBudget::default();
    assert_eq!(session.eval_expr_fast(&sum_expr, 0, def_b).status, EvalStatus::NormalForm);
    assert_eq!(
        session.eval_expr_as_sym_nat(&sum_expr, 0, def_b).and_then(|s| s.to_biguint_bounded(4_096)),
        Some(&ten_50 + &b_50)
    );
    assert_eq!(session.eval_expr_fast(&prod_expr, 0, def_b).status, EvalStatus::NormalForm);
    assert_eq!(
        session.eval_expr_as_sym_nat(&prod_expr, 0, def_b).and_then(|s| s.to_biguint_bounded(4_096)),
        Some(&ten_50 * &b_50)
    );
}

// ============================================================================
// Suite B — Blind Home Turf (`FastBlindPlan` vs raw `Blind::Pool`)
// ============================================================================

#[test]
fn suite_b_fused_plan_vs_raw_blind_pool() {
    let ir_add = lower_tree(&ast_add()).unwrap();
    let ir_mul = lower_tree(&ast_mul()).unwrap();
    let ir_divmod = lower_tree(&ast_divmod()).unwrap();
    let ir_fib = lower_tree(&ast_fib()).unwrap();
    let counter_pid = big(16_669);
    assert_eq!(encode_ast_pid(&ast_counter()), counter_pid);
    let ir_counter = lower_tree(
        &blind_decode(&BlindNat::from_biguint(counter_pid), &BlindLimits::default(), None).unwrap(),
    ).unwrap();
    let irs: Vec<Arc<RegionIr>> = vec![
        Arc::clone(&ir_add), Arc::clone(&ir_mul), Arc::clone(&ir_divmod),
        Arc::clone(&ir_fib), Arc::clone(&ir_counter),
    ];
    let (mut plan_pool, mut raw_pool) = (Pool::new(PoolConfig::default()), Pool::new(PoolConfig::default()));

    // 1. $poly(7, 5) == 54 (1 Blind call vs raw $mul + $add).
    let poly_plan = try_fuse_expr_to_plan(
        &open_bterm(add_b(0, mul_b(1, BTerm::Var(1), BTerm::Var(1)), BTerm::Var(0)), 5, 2), 5, 2, &irs,
    ).expect("$poly must fuse");
    let mut st = BlindStats::default();
    let poly_out = eval_fast_plan(&poly_plan, &[big(7), big(5)], &mut plan_pool, &mut st).unwrap();
    let raw_sq = raw_eval(&mut raw_pool, &ir_mul, &[7, 7, 0, 0], &BigUint::one())[2].clone();
    let raw_poly = raw_pool
        .evaluate(&ir_add, &[BlindNat::from_biguint(raw_sq), BlindNat::ZERO, BlindNat::from(5u64)], &BlindNat::ONE, None)
        .unwrap().values[1].to_biguint();
    assert_eq!((poly_out, st.blind_calls), (vec![raw_poly.clone()], 1));
    assert_eq!(raw_poly, big(54));

    // 2. $twice($inc, 40) == 42 (1 Blind call vs raw $add + $add).
    let twice = BTerm::lam(BTerm::lam(BTerm::app(BTerm::Var(1), BTerm::app(BTerm::Var(1), BTerm::Var(0)))));
    let inc = BTerm::lam(add_b(0, BTerm::Var(0), nat_b(1)));
    let twice_plan = try_fuse_expr_to_plan(
        &open_bterm(BTerm::app(BTerm::app(twice, inc), nat_b(40)), 5, 0), 5, 0, &irs,
    ).expect("$twice($inc, 40) must fuse");
    st = BlindStats::default();
    let twice_out = eval_fast_plan(&twice_plan, &[], &mut plan_pool, &mut st).unwrap();
    let raw_41 = raw_eval(&mut raw_pool, &ir_add, &[40, 0, 1], &BigUint::one())[1].clone();
    let raw_42 = raw_pool
        .evaluate(&ir_add, &[BlindNat::from_biguint(raw_41), BlindNat::ZERO, BlindNat::ONE], &BlindNat::ONE, None)
        .unwrap().values[1].to_biguint();
    assert_eq!((twice_out, st.blind_calls), (vec![raw_42.clone()], 1));
    assert_eq!(raw_42, big(42));

    // 3. $quot_and_rem_plus_one(43, 5) == (9, 3) (1 Blind call vs raw $divmod + $add).
    let qr_func = Func {
        arity: 2,
        assigns: vec![
            open_bterm(divmod_b(2, BTerm::Var(1), BTerm::Var(0)), 5, 2),
            open_bterm(BTerm::app(BTerm::Var(0), proj_b(12, 11)), 5, 3),
            open_bterm(BTerm::app(BTerm::Var(1), proj_b(12, 1)), 5, 4),
            open_bterm(add_b(0, BTerm::Var(1), nat_b(1)), 5, 5),
        ],
        returns: vec![open_bterm(BTerm::Var(0), 5, 6), open_bterm(BTerm::Var(1), 5, 6)],
    };
    let qr_plan = try_fuse_func_to_plan(&qr_func, 5, &irs).expect("$quot_and_rem_plus_one must fuse");
    st = BlindStats::default();
    let qr_out = eval_fast_plan(&qr_plan, &[big(43), big(5)], &mut plan_pool, &mut st).unwrap();
    let raw_dm = raw_eval(&mut raw_pool, &ir_divmod, &[43, 0, 0, 1, 5, 0, 1, 0, 0, 0, 0, 0], &BigUint::one());
    let raw_q1 = raw_pool
        .evaluate(&ir_add, &[BlindNat::from_biguint(raw_dm[11].clone()), BlindNat::ZERO, BlindNat::ONE], &BlindNat::ONE, None)
        .unwrap().values[1].to_biguint();
    assert_eq!((qr_out, st.blind_calls), (vec![raw_q1, raw_dm[1].clone()], 1));
    assert_eq!((raw_dm[11].clone(), raw_dm[1].clone()), (big(8), big(3)));

    // 4. Fib(16_000) (T = 16_000, 1 Blind call vs raw Pool::evaluate).
    let fib_step = BTerm::lam(BTerm::app(BTerm::Var(0), BTerm::Pid(3)));
    let fib_init = BTerm::lam(BTerm::app(BTerm::app(BTerm::app(BTerm::Var(0), nat_b(0)), nat_b(0)), nat_b(1)));
    let fib_plan = try_fuse_expr_to_plan(
        &open_bterm(BTerm::app(BTerm::app(nat_b(16_000), fib_step), fib_init), 5, 0), 5, 0, &irs,
    ).expect("Fib(16_000) must fuse");
    assert!(matches!(fib_plan, FastBlindPlan::SinglePid { steps: StepSpec::Literal(ref n), .. } if *n == big(16_000)));
    st = BlindStats::default();
    let fib_out = eval_fast_plan(&fib_plan, &[], &mut plan_pool, &mut st).unwrap();
    let raw_fib = raw_eval(&mut raw_pool, &ir_fib, &[0, 0, 1], &big(16_000));
    assert_eq!((fib_out, st.blind_calls, st.blind_tn_calls, st.total_logical_steps), (raw_fib.clone(), 1, 1, big(16_000)));
    assert_eq!(raw_fib[0].bits(), 11_107);

    // 5. T = 10^12 counter (PID 16669, 1 Blind call vs raw Pool::evaluate).
    let trillion = big(1_000_000_000_000);
    let cnt_step = BTerm::lam(BTerm::app(BTerm::Var(0), BTerm::Pid(4)));
    let cnt_init = BTerm::lam(BTerm::app(
        BTerm::app(BTerm::app(BTerm::app(BTerm::Var(0), nat_b(1)), nat_b(1)), nat_b(0)), nat_b(0),
    ));
    let cnt_plan = try_fuse_expr_to_plan(
        &open_bterm(BTerm::app(BTerm::app(BTerm::Nat(trillion.clone()), cnt_step), cnt_init), 5, 0), 5, 0, &irs,
    ).expect("counter 10^12 must fuse");
    st = BlindStats::default();
    let cnt_out = eval_fast_plan(&cnt_plan, &[], &mut plan_pool, &mut st).unwrap();
    let raw_cnt = raw_eval(&mut raw_pool, &ir_counter, &[1, 1, 0, 0], &trillion);
    assert_eq!((cnt_out, st.blind_calls, st.blind_tn_calls, st.total_logical_steps), (raw_cnt.clone(), 1, 1, trillion.clone()));
    assert_eq!(raw_cnt, vec![big(1), big(1), trillion, big(0)]);

    // Lazy PID compilation preserves ir_hash on all Fused plans.
    for plan in [&poly_plan, &twice_plan, &qr_plan] {
        let FastBlindPlan::Fused { ir, .. } = plan else { panic!("expected Fused") };
        let pid = compile_plan_to_pid(plan).expect("plan compiles to canonical PID");
        let rt = blind_decode(&BlindNat::from_biguint(pid), &BlindLimits::default(), None).unwrap();
        assert_eq!(lower_tree(&rt).unwrap().ir_hash, ir.ir_hash);
    }
}

// ============================================================================
// Suite C — Bit-for-Bit `PID -> LID` & `PEID -> LID` Parity (`Limb == Blind`)
// ============================================================================

fn test_vectors_for_width(w: usize) -> Vec<Vec<u64>> {
    let mut vecs = vec![
        vec![0u64; w],
        vec![1u64; w],
        vec![2u64; w],
        (0..w).map(|i| if i % 2 == 0 { 3 } else { 0 }).collect(),
        (0..w).map(|i| if i % 2 == 0 { 0 } else { 3 }).collect(),
        (0..w).map(|i| [4, 2, 1, 3, 0][i % 5]).collect(),
        (0..w).map(|i| [1, 4, 2, 0, 3][i % 5]).collect(),
    ];
    vecs.sort();
    vecs.dedup();
    vecs
}

#[test]
fn suite_c_pid_to_lid_exact_parity_1_to_50_and_arithmetic() {
    let mut limb = LimbEngine::default();
    let mut pool = Pool::new(PoolConfig::default());

    let mut pids: Vec<(String, BigUint)> = (1u64..=50).map(|n| (format!("PID({n})"), big(n))).collect();
    pids.push(("PID(415)".into(), big(415)));
    for (name, ast) in [
        ("$dup", ast_dup()), ("$add", ast_add()), ("$sub", ast_sub()),
        ("$mul", ast_mul()), ("$fib", ast_fib()), ("$counter", ast_counter()),
    ] {
        pids.push((name.into(), encode_ast_pid(&ast)));
    }

    let (mut total_register_checks, mut lid_buf) = (0usize, Vec::new());
    for (label, pid) in &pids {
        let blind_nodes = blind_decode(&BlindNat::from_biguint(pid.clone()), &BlindLimits::default(), None)
            .unwrap_or_else(|e| panic!("Blind decode {label}: {e}"));
        let ir = lower_tree(&blind_nodes).unwrap_or_else(|e| panic!("lower_tree {label}: {e}"));
        let (compiled, w) = pid_to_limb_nodes(pid).unwrap_or_else(|e| panic!("pid_to_limb_nodes {label}: {e}"));
        assert_eq!(w, ir.width, "width mismatch {label}");
        assert!(is_valid_closed(&compiled), "invalid closed Limb tape {label}");

        let lid = pid_to_lid(pid).unwrap_or_else(|e| panic!("pid_to_lid {label}: {e}"));
        lid_buf.clear();
        lid.decode(0, &mut lid_buf).expect("LID decode");
        assert_eq!(lid_buf, compiled, "PID -> LID roundtrip mismatch {label}");

        for init in test_vectors_for_width(w) {
            let expected = raw_eval(&mut pool, &ir, &init, &BigUint::one());
            let mut applied = compiled.clone();
            for &val in &init {
                applied = app_limb_closed(&applied, &encode_church(&big(val)).expect("church"));
            }
            for (j, exp_reg) in expected.iter().enumerate() {
                let full_term = app_limb_closed(&applied, &[LNode::var(w as u64, j as u64)]);
                let got_reg = eval_limb_church(&mut limb, &full_term);
                assert_eq!(&got_reg, exp_reg, "Limb != Blind at {label} init={init:?} reg={j}");
                total_register_checks += 1;
            }
        }
    }
    assert!(total_register_checks >= 500, "got {total_register_checks} register checks");

    // Bit-for-bit PEID -> LID parity (Limb normalize_tree == Blind eval_bridged_with_runtime).
    let (pid_add, pid_mul, pid_sub) = (encode_ast_pid(&ast_add()), encode_ast_pid(&ast_mul()), encode_ast_pid(&ast_sub()));
    let mut pair_pids = vec![pid_add.clone(), pid_mul.clone()];
    pair_pids.sort();
    let (add_i, mul_i) = if pair_pids[0] == pid_add { (0, 1) } else { (1, 0) };
    let peid_cases = [
        BridgedExpr { pids: vec![pid_add], expr: open_bterm(add_b(0, nat_b(3), nat_b(4)), 1, 0) },
        BridgedExpr { pids: vec![pid_mul], expr: open_bterm(mul_b(0, nat_b(3), nat_b(4)), 1, 0) },
        BridgedExpr {
            pids: vec![pid_sub],
            expr: open_bterm(BTerm::app(call_pid_b(0, vec![nat_b(5), nat_b(2), nat_b(0)]), proj_b(3, 2)), 1, 0),
        },
        BridgedExpr { pids: pair_pids, expr: open_bterm(add_b(add_i, mul_b(mul_i, nat_b(2), nat_b(3)), nat_b(4)), 2, 0) },
    ];
    for (idx, be) in peid_cases.iter().enumerate() {
        let limb_nodes = peid_to_limb_nodes(be, &mut NatToLimb::Unfold { max_nat: 64 }).expect("peid_to_limb_nodes");
        assert!(is_valid_closed(&limb_nodes));
        let lid = peid_to_lid(be, &mut NatToLimb::Unfold { max_nat: 64 }).expect("peid_to_lid");
        lid_buf.clear();
        lid.decode(0, &mut lid_buf).expect("PEID LID decode");
        assert_eq!(lid_buf, limb_nodes);

        let limb_val = eval_limb_church(&mut limb, &limb_nodes);
        let mut rt = BlindRuntime::new(&be.pids).expect("BlindRuntime");
        let bterm = eval_bridged_with_runtime(&be.expr, &mut rt, EvalBudget::default()).expect("eval_bridged");
        let blind_val = bterm_as_nat(&bterm, &mut rt, EvalBudget::default()).expect("bterm_as_nat");
        assert_eq!(limb_val, blind_val, "PEID[{idx}] Limb != Blind");
    }
}

// ============================================================================
// Suite D — Unified Prover & Certified Golf Parity (v0.3.0)
// ============================================================================

#[test]
fn suite_d_prover_and_golf_semantic_parity() {
    let om = prove_lid(&big(441), false);
    assert_eq!((om.verdict, om.backend), (ProveVerdict::NonTerminating, ProveBackend::LimbProveTree));
    assert!(om.cert_tag.is_some() && om.lean_cert.is_some());

    let mut pool = default_pool();
    let never = prove_blind_stop(
        &big(16_669), &[big(1), big(1), big(0), big(0)], 1, &big(1_000_000_000), &mut pool,
    ).expect("prove_blind_stop PID 16669");
    assert_eq!((never.verdict, never.backend), (ProveVerdict::NonTerminating, ProveBackend::BlindPool));
    assert!(never.cert_tag.is_some() && never.lean_cert.is_some());

    // Certified --golf on $add and PID 19 preserves exact bit-for-bit Blind register outputs!
    let mut limb = LimbEngine::default();
    for pid in [encode_ast_pid(&ast_add()), big(19)] {
        let ir = lower_tree(&blind_decode(&BlindNat::from_biguint(pid.clone()), &BlindLimits::default(), None).unwrap()).unwrap();
        let rep = golf_pid(&pid, GolfMetric::Nodes).expect("golf_pid").expect("golf report");
        assert!(rep.after_nodes <= rep.before_nodes && is_valid_closed(&rep.nodes));
        for init in test_vectors_for_width(ir.width).into_iter().take(4) {
            let expected = raw_eval(&mut pool, &ir, &init, &BigUint::one());
            let mut applied = rep.nodes.clone();
            for &val in &init {
                applied = app_limb_closed(&applied, &encode_church(&big(val)).expect("church"));
            }
            for (j, exp_reg) in expected.iter().enumerate() {
                let got = eval_limb_church(&mut limb, &app_limb_closed(&applied, &[LNode::var(ir.width as u64, j as u64)]));
                assert_eq!(&got, exp_reg, "golfed PID {pid} init={init:?} reg={j}");
            }
        }
    }
}
