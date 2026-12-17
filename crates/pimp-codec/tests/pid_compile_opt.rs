//! Integration tests for pure-beta `pid_compile --opt` compression and semantic parity.
//! Zero floating-point arithmetic.

use blind_bigint::Nat as BlindNat;
use blind_codec::{Limits, Node as BlindNode, Row};
use limb_codec::prelude::is_valid_closed;
use num_bigint::BigUint;
use pimp_codec::{
    blind_nodes_to_limb_nodes, blind_nodes_to_limb_nodes_with, decode_eid_u64_fast, peid_to_lid,
    peid_to_lid_with, peid_to_limb_nodes, peid_to_limb_nodes_with, pid_to_lid, pid_to_lid_with,
    pid_to_limb_nodes, pid_to_limb_nodes_with, pimp_to_limb_nodes, BridgedExpr, Expr, NatToLimb,
    Node, NodeKind, PidCompileOpts,
};

#[derive(Clone)]
enum Val {
    Clo(usize, u64, Vec<Val>),
    Inc,
    Num(u64),
    Tuple(Vec<u64>),
    Collect(usize, Vec<u64>),
}

fn eval_at(ns: &[limb_codec::Node], i: usize, skip: u64, env: Vec<Val>) -> Val {
    let n = ns[i];
    if n.k > skip {
        return Val::Clo(i, n.k - skip, env);
    }
    if !n.is_app() {
        return env[n.v as usize].clone();
    }
    let f = eval_at(ns, i + 1, 0, env.clone());
    let a = eval_at(ns, n.right, 0, env);
    apply(ns, f, a)
}

fn apply(ns: &[limb_codec::Node], f: Val, a: Val) -> Val {
    match f {
        Val::Clo(i, rem, mut env) => {
            env.push(a);
            eval_at(ns, i, ns[i].k - (rem - 1), env)
        }
        Val::Inc => match a {
            Val::Num(x) => Val::Num(x + 1),
            _ => panic!("expected Num"),
        },
        Val::Collect(rem, mut acc) => {
            let Val::Num(v) = apply(ns, apply(ns, a, Val::Inc), Val::Num(0)) else {
                panic!("expected Church Nat");
            };
            acc.push(v);
            if rem <= 1 {
                Val::Tuple(acc)
            } else {
                Val::Collect(rem - 1, acc)
            }
        }
        _ => panic!("unexpected apply target"),
    }
}

fn run_cps(nodes: &[limb_codec::Node], inputs: &[u64]) -> Vec<u64> {
    let mut tape = nodes.to_vec();
    let mut starts = Vec::with_capacity(inputs.len());
    for &n in inputs {
        starts.push(tape.len());
        let e = Expr {
            nodes: vec![Node {
                k: 0,
                kind: NodeKind::Nat(BigUint::from(n)),
            }],
        };
        let mut cn = pimp_to_limb_nodes(&e, 0, &mut NatToLimb::Unfold { max_nat: 200 }).unwrap();
        let off = tape.len();
        for node in &mut cn {
            if node.is_app() {
                node.right += off;
            }
        }
        tape.extend(cn);
    }
    let mut cur = eval_at(&tape, 0, 0, Vec::new());
    for s in starts {
        cur = apply(&tape, cur, eval_at(&tape, s, 0, Vec::new()));
    }
    let Val::Tuple(out) = apply(&tape, cur, Val::Collect(inputs.len(), Vec::new())) else {
        panic!("expected Tuple");
    };
    out
}

fn ord(s: &[u32], g: &[u32], t: &[u32]) -> BlindNode {
    BlindNode::Ordinary(Row::new(s, g, t))
}

#[test]
fn pid_compile_opt_exact_reductions_and_semantic_parity() {
    let opt = PidCompileOpts { optimize: true };

    // 1. PID 19: 17 -> 9 tape nodes
    let p19 = BigUint::from(19u32);
    let (def19, w19) = pid_to_limb_nodes(&p19).unwrap();
    let (opt19, wo19) = pid_to_limb_nodes_with(&p19, opt).unwrap();
    assert_eq!((w19, wo19, def19.len(), opt19.len()), (2, 2, 17, 9));
    assert!(is_valid_closed(&opt19));
    for inp in [[0, 4], [3, 4], [1, 0], [0, 0]] {
        assert_eq!(run_cps(&def19, &inp), run_cps(&opt19, &inp));
    }

    // 2. $sub (PID 640): 45 -> 35 tape nodes
    let p640 = BigUint::from(640u32);
    let (def640, w640) = pid_to_limb_nodes(&p640).unwrap();
    let (opt640, wo640) = pid_to_limb_nodes_with(&p640, opt).unwrap();
    assert_eq!((w640, wo640, def640.len(), opt640.len()), (3, 3, 45, 35));
    assert!(is_valid_closed(&opt640));
    for inp in [[5, 2, 1], [2, 5, 1], [0, 3, 4], [4, 4, 2]] {
        assert_eq!(run_cps(&def640, &inp), run_cps(&opt640, &inp));
    }

    // 3. 1-guard and 2-guard drains + guarded moves
    let g1_drain = [ord(&[0], &[1], &[])];
    let (d_g1, _) = blind_nodes_to_limb_nodes(&g1_drain).unwrap();
    let (o_g1, _) = blind_nodes_to_limb_nodes_with(&g1_drain, opt).unwrap();
    assert!(is_valid_closed(&o_g1) && o_g1.len() < d_g1.len());
    for inp in [[4, 0], [4, 1], [4, 3], [0, 2]] {
        assert_eq!(run_cps(&d_g1, &inp), run_cps(&o_g1, &inp));
    }

    let g2_drain = [ord(&[0], &[1, 2], &[])];
    let (d_g2, _) = blind_nodes_to_limb_nodes(&g2_drain).unwrap();
    let (o_g2, _) = blind_nodes_to_limb_nodes_with(&g2_drain, opt).unwrap();
    assert!(is_valid_closed(&o_g2) && o_g2.len() < d_g2.len());
    for inp in [[4, 0, 2], [4, 2, 0], [4, 2, 3], [0, 2, 3]] {
        assert_eq!(run_cps(&d_g2, &inp), run_cps(&o_g2, &inp));
    }

    let g2_move = [ord(&[0], &[1, 2], &[3]), ord(&[0], &[1, 2], &[3, 4])];
    for rows in [&g2_move[..1], &g2_move[1..]] {
        let (dr, w) = blind_nodes_to_limb_nodes(rows).unwrap();
        let (or, _) = blind_nodes_to_limb_nodes_with(rows, opt).unwrap();
        assert!(is_valid_closed(&or) && or.len() < dr.len());
        let samples: Vec<Vec<u64>> = if w == 4 {
            vec![vec![4, 1, 0, 2], vec![4, 2, 3, 2], vec![4, 2, 3, 0]]
        } else {
            vec![vec![4, 1, 0, 2, 1], vec![4, 2, 3, 2, 1], vec![4, 2, 3, 0, 0]]
        };
        for inp in samples {
            assert_eq!(run_cps(&dr, &inp), run_cps(&or, &inp));
        }
    }

    // 4. Non-destructive sub: 51 -> 21 (<= 23)
    let nondest_sub = [ord(&[2], &[], &[]), ord(&[0, 1], &[], &[2]), ord(&[2], &[], &[1])];
    let (d_nds, _) = blind_nodes_to_limb_nodes(&nondest_sub).unwrap();
    let (o_nds, _) = blind_nodes_to_limb_nodes_with(&nondest_sub, opt).unwrap();
    assert_eq!((d_nds.len(), o_nds.len()), (51, 21));
    assert!(is_valid_closed(&o_nds));
    for inp in [[5, 2, 9], [2, 5, 9], [4, 4, 3], [0, 3, 7]] {
        assert_eq!(run_cps(&d_nds, &inp), run_cps(&o_nds, &inp));
    }

    // 5. Raw PID 81595 ($mul) soundness on NON-ZERO reg 3 (live input!)
    let p81595 = BigUint::from(81_595u32);
    let (def_mul, w_mul) = pid_to_limb_nodes(&p81595).unwrap();
    let (opt_mul, _) = pid_to_limb_nodes_with(&p81595, opt).unwrap();
    assert_eq!((w_mul, def_mul.len()), (4, 45));
    assert!(is_valid_closed(&opt_mul));
    for inp in [[2, 3, 0, 5], [3, 4, 1, 2], [0, 3, 1, 5], [2, 3, 0, 0]] {
        assert_eq!(run_cps(&def_mul, &inp), run_cps(&opt_mul, &inp));
    }
    assert_eq!(run_cps(&opt_mul, &[2, 3, 0, 5]), vec![0, 8, 11, 0]);

    // 6. Entry-zero $mul: 45 -> 33 tape nodes!
    let mut ez_mul = vec![ord(&[3], &[], &[])];
    ez_mul.extend(
        blind_codec::decode(&BlindNat::from_le_bytes(&p81595.to_bytes_le()), &Limits::default(), None)
            .unwrap(),
    );
    let (d_ezm, _) = blind_nodes_to_limb_nodes(&ez_mul).unwrap();
    let (o_ezm, _) = blind_nodes_to_limb_nodes_with(&ez_mul, opt).unwrap();
    assert_eq!((d_ezm.len(), o_ezm.len()), (45, 33));
    assert!(is_valid_closed(&o_ezm));
    for inp in [[0, 4, 1, 9], [3, 5, 2, 7], [4, 0, 1, 5], [2, 3, 0, 5]] {
        assert_eq!(run_cps(&d_ezm, &inp), run_cps(&o_ezm, &inp));
    }
}

#[test]
fn pid_compile_opt_sweep_pids_and_bridged_peid() {
    let opt = PidCompileOpts { optimize: true };

    for pid in (1u64..=60).chain([415, 640, 3065, 11_151]) {
        let bp = BigUint::from(pid);
        let (dn, w) = pid_to_limb_nodes(&bp).unwrap();
        let (on, ow) = pid_to_limb_nodes_with(&bp, opt).unwrap();
        assert_eq!(w, ow, "PID {pid}");
        assert!(is_valid_closed(&on), "PID {pid} invalid closed");
        assert!(on.len() <= dn.len(), "PID {pid} grew: {} -> {}", dn.len(), on.len());
        let mut back = Vec::new();
        pid_to_lid_with(&bp, opt).unwrap().decode(0, &mut back).unwrap();
        assert_eq!(back, on, "PID {pid} LID roundtrip");
        assert_eq!(
            pid_to_lid(&bp).unwrap(),
            pid_to_lid_with(&bp, PidCompileOpts::default()).unwrap()
        );
        for seed in 0u64..3 {
            let inp: Vec<u64> = (0..w).map(|i| (seed + i as u64) % 4).collect();
            assert_eq!(run_cps(&dn, &inp), run_cps(&on, &inp), "PID {pid} inp={inp:?}");
        }
    }

    let gcall = [BlindNode::Call {
        header: Row::new([0].as_slice(), [1].as_slice(), [2].as_slice()),
        body: vec![ord(&[1, 3], &[], &[4]), ord(&[4], &[], &[3])],
    }];
    let (dc, _) = blind_nodes_to_limb_nodes(&gcall).unwrap();
    let (oc, _) = blind_nodes_to_limb_nodes_with(&gcall, opt).unwrap();
    assert!(is_valid_closed(&oc) && oc.len() < dc.len());
    for inp in [[5, 2, 10, 1, 0], [2, 5, 10, 1, 0], [0, 3, 2, 1, 4], [3, 0, 2, 1, 4]] {
        assert_eq!(run_cps(&dc, &inp), run_cps(&oc, &inp));
    }

    let be = BridgedExpr {
        pids: vec![BigUint::from(19u32), BigUint::from(640u32)],
        expr: decode_eid_u64_fast(5, 2).unwrap(),
    };
    let d_pe = peid_to_limb_nodes(&be, &mut NatToLimb::BalancedBinary).unwrap();
    let o_pe = peid_to_limb_nodes_with(&be, &mut NatToLimb::BalancedBinary, opt).unwrap();
    assert!(is_valid_closed(&o_pe) && o_pe.len() < d_pe.len());
    assert_eq!(
        peid_to_lid(&be, &mut NatToLimb::BalancedBinary).unwrap(),
        peid_to_lid_with(&be, &mut NatToLimb::BalancedBinary, PidCompileOpts::default()).unwrap()
    );
    let mut dec = Vec::new();
    peid_to_lid_with(&be, &mut NatToLimb::BalancedBinary, opt)
        .unwrap()
        .decode(0, &mut dec)
        .unwrap();
    assert_eq!(dec, o_pe);
}

#[test]
fn pid_compile_opt_adversarial_edge_cases() {
    let opt = PidCompileOpts { optimize: true };

    // 1. Entry-zero scratch that becomes NON-ZERO at body exit MUST NOT be elided!
    let non_exit_zero_call = [
        ord(&[2], &[], &[]),
        BlindNode::Call {
            header: Row::new([0].as_slice(), [].as_slice(), [].as_slice()),
            body: vec![ord(&[2], &[], &[3]), ord(&[1], &[], &[2, 4]), ord(&[4], &[], &[1])],
        },
    ];
    let (dn, _) = blind_nodes_to_limb_nodes(&non_exit_zero_call).unwrap();
    let (on, _) = blind_nodes_to_limb_nodes_with(&non_exit_zero_call, opt).unwrap();
    assert!(is_valid_closed(&on));
    for inp in [[0, 3, 9, 0, 0], [1, 3, 9, 0, 0], [2, 3, 9, 0, 0], [3, 2, 7, 1, 0]] {
        assert_eq!(run_cps(&dn, &inp), run_cps(&on, &inp), "inp={inp:?}");
    }

    // 2. 2-guard 2-source with 2 targets (triggers Cond::Bool + Add inlining)
    let g2_delta = [ord(&[0, 1], &[2, 3], &[4, 5])];
    let (d2, _) = blind_nodes_to_limb_nodes(&g2_delta).unwrap();
    let (o2, _) = blind_nodes_to_limb_nodes_with(&g2_delta, opt).unwrap();
    assert!(is_valid_closed(&o2) && o2.len() < d2.len());
    for inp in [[5, 2, 1, 1, 3, 4], [5, 2, 0, 1, 3, 4], [2, 5, 2, 3, 0, 1]] {
        assert_eq!(run_cps(&d2, &inp), run_cps(&o2, &inp));
    }

    // 3. Equal-source (v0 == v1) unguarded and guarded delta
    let eq_un = [ord(&[1], &[], &[]), ord(&[2], &[], &[]), ord(&[0], &[], &[1, 2]), ord(&[1, 2], &[], &[3])];
    let (de, _) = blind_nodes_to_limb_nodes(&eq_un).unwrap();
    let (oe, _) = blind_nodes_to_limb_nodes_with(&eq_un, opt).unwrap();
    assert!(is_valid_closed(&oe) && oe.len() < de.len());
    for inp in [[4, 9, 8, 2], [0, 5, 6, 3]] {
        assert_eq!(run_cps(&de, &inp), run_cps(&oe, &inp));
    }

    let eq_gd = [ord(&[1], &[], &[]), ord(&[2], &[], &[]), ord(&[0], &[], &[1, 2]), ord(&[1, 2], &[4], &[3])];
    let (dg, _) = blind_nodes_to_limb_nodes(&eq_gd).unwrap();
    let (og, _) = blind_nodes_to_limb_nodes_with(&eq_gd, opt).unwrap();
    assert!(is_valid_closed(&og) && og.len() < dg.len());
    for inp in [[4, 9, 8, 2, 0], [4, 9, 8, 2, 3], [0, 5, 6, 3, 2]] {
        assert_eq!(run_cps(&dg, &inp), run_cps(&og, &inp));
    }
}
