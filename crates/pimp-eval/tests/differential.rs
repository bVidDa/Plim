//! Differential oracle tests for `pimp-eval`:
//! 1. `DagEngine` vs `limb_eval::Engine` on `LID 0..2_000`
//! 2. `BlindRuntime` CPS `$add`/`$sub`/`$mul`/`$divmod` vs direct `blind_core::Pool::evaluate`
//! 3. `census_eids(0, 5_000)` O(1) cycle detection + top equivalence class verification
//!
//! Zero floating-point arithmetic.

use blind_bigint::Nat;
use blind_codec::{encode as blind_encode, Limits as BlindLimits, Node as BNode, Row};
use blind_core::{Pool, PoolConfig};
use limb_codec::{Limits as LimbLimits, Rank, Status as LimbStatus};
use limb_eval::Engine as LimbEngine;
use num_bigint::BigUint;
use pimp_codec::{decode_eid_u64, encode_eid, limb_nodes_to_pimp, Expr, Node, NodeKind};
use pimp_eval::{
    bterm_as_nat, census_eids, BTerm, BlindRuntime, DagEngine, DagStatus, EvalBudget,
};

fn app_expr(left: Expr, right: Expr) -> Expr {
    let mut nodes = Vec::with_capacity(1 + left.nodes.len() + right.nodes.len());
    nodes.push(Node { k: 0, kind: NodeKind::App { right: 1 + left.nodes.len() } });
    for mut n in left.nodes {
        if let NodeKind::App { right } = &mut n.kind { *right += 1; }
        nodes.push(n);
    }
    let offset = nodes.len();
    for mut n in right.nodes {
        if let NodeKind::App { right } = &mut n.kind { *right += offset; }
        nodes.push(n);
    }
    Expr { nodes }
}

fn selector(width: usize, pos: usize) -> BTerm {
    let mut term = BTerm::Var((width - 1 - pos) as u32);
    for _ in 0..width {
        term = BTerm::lam(term);
    }
    term
}

fn cps_pid_call(pid_idx: usize, canon_inputs: &[BigUint], out_pos: usize) -> BTerm {
    let mut call = BTerm::Pid(pid_idx);
    for val in canon_inputs {
        call = BTerm::app(call, BTerm::Nat(val.clone()));
    }
    BTerm::app(call, selector(canon_inputs.len(), out_pos))
}

struct BlindProgSpec {
    pid: BigUint,
    pid_nat: Nat,
    order: Vec<u32>,
}

impl BlindProgSpec {
    fn compile(tree: &[BNode]) -> Self {
        let (pid_nat, order) = blind_encode(tree, &BlindLimits::default()).unwrap();
        Self { pid: pid_nat.to_biguint(), pid_nat, order }
    }

    fn canon_pos(&self, orig_var: u32) -> usize {
        self.order.iter().position(|&v| v == orig_var).unwrap()
    }

    fn canon_inputs(&self, orig_vals: &[BigUint]) -> Vec<BigUint> {
        self.order.iter().map(|&orig| orig_vals[orig as usize].clone()).collect()
    }
}

fn build_arithmetic_specs() -> [BlindProgSpec; 4] {
    // $add(x=0, y=2) -> r=1: (x||r) (y||r)
    let add = BlindProgSpec::compile(&[
        BNode::Ordinary(Row::new(&[0u32][..], &[][..], &[1u32][..])),
        BNode::Ordinary(Row::new(&[2u32][..], &[][..], &[1u32][..])),
    ]);

    // $sub(x=0, y=1) -> r=2: (x,y) (x||r)
    let sub = BlindProgSpec::compile(&[
        BNode::Ordinary(Row::new(&[0u32, 1][..], &[][..], &[][..])),
        BNode::Ordinary(Row::new(&[0u32][..], &[][..], &[2u32][..])),
    ]);

    // $mul(x=0, y=1) -> r=2 (t=3): [x (y||r,t) (t||y)]
    let mul = BlindProgSpec::compile(&[BNode::Call {
        header: Row::new(&[0u32][..], &[][..], &[][..]),
        body: vec![
            BNode::Ordinary(Row::new(&[1u32][..], &[][..], &[2u32, 3][..])),
            BNode::Ordinary(Row::new(&[3u32][..], &[][..], &[1u32][..])),
        ],
    }]);

    // $divmod(n=0, d=4) -> q=11, rem=1; const 1=[go=3, one=6]; temps t=2, u=5, ok=7, one_bak=8, trash=9, d_add=10
    let divmod = BlindProgSpec::compile(&[
        BNode::Ordinary(Row::new(&[0u32][..], &[][..], &[1u32, 2][..])),
        BNode::Call {
            header: Row::new(&[2u32][..], &[3u32][..], &[][..]),
            body: vec![
                BNode::Ordinary(Row::new(&[1u32, 4][..], &[][..], &[5u32][..])),
                BNode::Ordinary(Row::new(&[6u32][..], &[][..], &[7u32, 8][..])),
                BNode::Ordinary(Row::new(&[8u32][..], &[][..], &[6u32][..])),
                BNode::Ordinary(Row::new(&[7u32][..], &[4u32][..], &[9u32][..])),
                BNode::Ordinary(Row::new(&[5u32][..], &[4u32][..], &[1u32, 10][..])),
                BNode::Ordinary(Row::new(&[5u32][..], &[][..], &[4u32][..])),
                BNode::Ordinary(Row::new(&[10u32][..], &[][..], &[4u32][..])),
                BNode::Ordinary(Row::new(&[3u32][..], &[][..], &[9u32][..])),
                BNode::Ordinary(Row::new(&[7u32][..], &[][..], &[3u32, 11][..])),
            ],
        },
    ]);

    [add, sub, mul, divmod]
}

#[test]
fn dag_engine_vs_limb_engine_on_lid_0_2000() {
    let mut dag = DagEngine::new(200_000, 256);
    let mut limb = LimbEngine::default();
    let limb_limits = LimbLimits { context: 0, steps: 50_000, nodes: 65_536 };

    let mut limb_nodes = Vec::new();
    let mut limb_out = Vec::new();
    let mut normal_agreed = 0u64;
    let mut cycle_agreed = 0u64;

    for lid in 0u64..2_000 {
        limb_nodes.clear();
        Rank::from(lid).decode(0, &mut limb_nodes).unwrap();
        let pimp_expr = limb_nodes_to_pimp(&limb_nodes);

        let dag_res = dag.normalize_expr(&pimp_expr, 0);
        limb_out.clear();
        let (limb_status, _) = limb.normalize_tree(&limb_nodes, limb_limits, &mut limb_out).unwrap();

        match (dag_res.status, limb_status) {
            (DagStatus::Normal, LimbStatus::Normal) => {
                let dag_nf = dag_res.expr.expect("normal DagResult must serialize to Expr");
                let dag_eid = encode_eid(&dag_nf, 0).unwrap();
                let limb_eid = encode_eid(&limb_nodes_to_pimp(&limb_out), 0).unwrap();
                assert_eq!(dag_eid, limb_eid, "normal-form EID mismatch on LID {lid}");
                normal_agreed += 1;
            }
            (DagStatus::Cycle, LimbStatus::Cycle) => {
                cycle_agreed += 1;
            }
            (DagStatus::Normal, LimbStatus::Cycle) | (DagStatus::Cycle, LimbStatus::Normal) => {
                panic!("soundness mismatch on LID {lid}: dag={:?}, limb={:?}", dag_res.status, limb_status);
            }
            (DagStatus::Normal, other) => {
                panic!("LID {lid}: DagEngine normalized but Limb stopped with {other:?}");
            }
            (other, LimbStatus::Normal) => {
                panic!("LID {lid}: Limb normalized but DagEngine stopped with {other:?}");
            }
            (DagStatus::Cycle, other) => {
                // DagEngine hash-consed cycle detection may catch cycles Limb hits a limit on,
                // but verify Limb did not claim Normal (already ruled out above).
                assert_ne!(other, LimbStatus::Normal);
            }
            (other, LimbStatus::Cycle) => {
                panic!("LID {lid}: Limb detected Cycle but DagEngine stopped with {other:?}");
            }
            _ => {}
        }
    }

    assert!(normal_agreed > 1_800, "expected > 1,800 agreed normal forms, got {normal_agreed}");
    assert!(cycle_agreed > 0, "expected real cycle agreement on LID 0..2000, got 0");
}

#[test]
fn blind_runtime_cps_arithmetic_vs_direct_pool_evaluate() {
    let specs = build_arithmetic_specs();
    let pids: Vec<BigUint> = specs.iter().map(|s| s.pid.clone()).collect();
    let mut rt = BlindRuntime::new(&pids).unwrap();

    let mut cfg = PoolConfig::default();
    cfg.bit_budget.max_value_bits = Some(1 << 26);
    let mut pool = Pool::new(cfg);
    let bl = BlindLimits::default();
    let irs: Vec<_> = specs.iter().map(|s| pool.analyze(&s.pid_nat, &bl, None).unwrap()).collect();

    let budget = EvalBudget::default();
    let one_step = Nat::from(1u64);
    let edges: [u64; 5] = [0, 1, 7, 43, 1_000_000_000_000_000];

    let add_out = specs[0].canon_pos(1);
    let sub_out = specs[1].canon_pos(2);
    let mul_out = specs[2].canon_pos(2);
    let div_q_out = specs[3].canon_pos(11);
    let div_r_out = specs[3].canon_pos(1);

    for &a in &edges {
        let ba = BigUint::from(a);
        for &b in &edges {
            let bb = BigUint::from(b);

            // 1. $add(a, b)
            let add_in = specs[0].canon_inputs(&[ba.clone(), BigUint::from(0u32), bb.clone()]);
            let add_nat: Vec<Nat> = add_in.iter().map(|v| Nat::from_biguint(v.clone())).collect();
            let direct_add = pool.evaluate(&irs[0], &add_nat, &one_step, None).unwrap().values[add_out].to_biguint();
            let cps_add = bterm_as_nat(&cps_pid_call(0, &add_in, add_out), &mut rt, budget).unwrap();
            let expect_add = &ba + &bb;
            assert_eq!(cps_add, direct_add, "$add({a}, {b}) CPS vs Pool mismatch");
            assert_eq!(cps_add, expect_add, "$add({a}, {b}) math mismatch");

            // 2. $sub(a, b)
            let sub_in = specs[1].canon_inputs(&[ba.clone(), bb.clone(), BigUint::from(0u32)]);
            let sub_nat: Vec<Nat> = sub_in.iter().map(|v| Nat::from_biguint(v.clone())).collect();
            let direct_sub = pool.evaluate(&irs[1], &sub_nat, &one_step, None).unwrap().values[sub_out].to_biguint();
            let cps_sub = bterm_as_nat(&cps_pid_call(1, &sub_in, sub_out), &mut rt, budget).unwrap();
            let expect_sub = BigUint::from(a.saturating_sub(b));
            assert_eq!(cps_sub, direct_sub, "$sub({a}, {b}) CPS vs Pool mismatch");
            assert_eq!(cps_sub, expect_sub, "$sub({a}, {b}) math mismatch");

            // 3. $mul(a, b)
            let mul_in = specs[2].canon_inputs(&[ba.clone(), bb.clone(), BigUint::from(0u32), BigUint::from(0u32)]);
            let mul_nat: Vec<Nat> = mul_in.iter().map(|v| Nat::from_biguint(v.clone())).collect();
            let direct_mul = pool.evaluate(&irs[2], &mul_nat, &one_step, None).unwrap().values[mul_out].to_biguint();
            let cps_mul = bterm_as_nat(&cps_pid_call(2, &mul_in, mul_out), &mut rt, budget).unwrap();
            let expect_mul = &ba * &bb;
            assert_eq!(cps_mul, direct_mul, "$mul({a}, {b}) CPS vs Pool mismatch");
            assert_eq!(cps_mul, expect_mul, "$mul({a}, {b}) math mismatch");

            // 4. $divmod(a, b) for b > 0 (plus zero-divisor parity on small a)
            if b > 0 || a <= 43 {
                let mut orig = vec![BigUint::from(0u32); 12];
                orig[0] = ba.clone();
                orig[3] = BigUint::from(1u32); // go = 1
                orig[4] = bb.clone();
                orig[6] = BigUint::from(1u32); // one = 1
                let dm_in = specs[3].canon_inputs(&orig);
                let dm_nat: Vec<Nat> = dm_in.iter().map(|v| Nat::from_biguint(v.clone())).collect();
                let direct_dm = pool.evaluate(&irs[3], &dm_nat, &one_step, None).unwrap();
                let direct_q = direct_dm.values[div_q_out].to_biguint();
                let direct_r = direct_dm.values[div_r_out].to_biguint();

                let cps_q = bterm_as_nat(&cps_pid_call(3, &dm_in, div_q_out), &mut rt, budget).unwrap();
                let cps_r = bterm_as_nat(&cps_pid_call(3, &dm_in, div_r_out), &mut rt, budget).unwrap();
                assert_eq!((&cps_q, &cps_r), (&direct_q, &direct_r), "$divmod({a}, {b}) CPS vs Pool mismatch");
                if let (Some(q), Some(r)) = (a.checked_div(b), a.checked_rem(b)) {
                    assert_eq!(cps_q, BigUint::from(q), "$divmod({a}, {b}) quotient mismatch");
                    assert_eq!(cps_r, BigUint::from(r), "$divmod({a}, {b}) remainder mismatch");
                }
            }
        }
    }

    assert!(rt.stats.blind_calls >= 100);
    assert_eq!(rt.stats.blind_t1_calls, rt.stats.blind_calls);
    assert_eq!(rt.stats.blind_tn_calls, 0);
}

#[test]
fn census_eids_5000_detects_cycles_and_top_identity_class() {
    let budget = EvalBudget::default();
    let rep = census_eids(&BigUint::from(0u32), 5_000, 0, budget);

    assert_eq!(rep.count, 5_000);
    assert!(rep.cycles > 0, "census_eids(0, 5000) must detect real cycles via DagEngine");
    assert_eq!(
        rep.normal_forms + rep.cycles + rep.step_limits + rep.node_limits + rep.expand_limits,
        5_000,
    );
    assert!(!rep.top_classes.is_empty());
    assert_eq!(rep.top_classes[0].nf_eid, BigUint::from(0u32));
    assert_eq!(rep.top_classes[0].sample_fmt, "λv0. v0");
    assert_eq!(rep.top_classes[0].min_eid, BigUint::from(0u32));

    // Explicit Omega = (λv0. v0 v0) (λv0. v0 v0) caught as Cycle in O(1)
    let w = decode_eid_u64(6, 0).unwrap();
    let omega_eid = encode_eid(&app_expr(w.clone(), w), 0).unwrap();
    let omega_rep = census_eids(&omega_eid, 1, 0, budget);
    assert_eq!((omega_rep.count, omega_rep.cycles, omega_rep.normal_forms), (1, 1, 0));
}
