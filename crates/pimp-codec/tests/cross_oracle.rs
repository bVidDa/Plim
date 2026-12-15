//! Cross-oracle integration tests for `pimp-codec` (`eid-v1`, `fid-v1`, `peid-v1`, `pfid-v1`,
//! and `Pimp <-> Limb` interop). Zero floating-point arithmetic.

use limb_codec::Rank;
use num_bigint::BigUint;
use num_traits::{One, ToPrimitive};
use pimp_codec::{
    decode_eid, decode_eid_u64, decode_eid_u64_fast, decode_fid, decode_fid_u64, decode_peid,
    decode_peid_u64, decode_pfid, decode_pfid_u64, eid_to_lid, encode_eid, encode_fid,
    encode_peid, encode_pfid, format_bridged_expr, format_expr, lid_to_eid, lower_single_output,
    pimp_to_limb_nodes, substitute_abstracted_nats, BridgedExpr, BridgedFunc, CodecError, Expr,
    Func, InteropError, NatToLimb, Node, NodeKind, EID_FORMAT_ID, FID_FORMAT_ID, GAMMA,
    PEID_FORMAT_ID, PFID_FORMAT_ID,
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

fn nat_expr(val: BigUint) -> Expr {
    Expr { nodes: vec![Node { k: 0, kind: NodeKind::Nat(val) }] }
}

fn var_expr(k: u64, level: u64) -> Expr {
    Expr { nodes: vec![Node { k, kind: NodeKind::Var(level) }] }
}

#[test]
fn golden_vectors_all_four_codecs() {
    assert_eq!(EID_FORMAT_ID, "eid-v1");
    assert_eq!(FID_FORMAT_ID, "fid-v1");
    assert_eq!(PEID_FORMAT_ID, "peid-v1");
    assert_eq!(PFID_FORMAT_ID, "pfid-v1");
    assert_eq!(GAMMA, 8);

    // eid-v1 golden table
    let eid_golden = [
        (0u64, "λv0. v0"),
        (1, "(λv0. v0) (λv0. v0)"),
        (2, "0"),
        (3, "λv0. λv1. v0"),
        (5, "1"),
        (6, "λv0. v0 v0"),
        (7, "0 (λv0. v0)"),
        (8, "2"),
    ];
    for (n, expected_fmt) in eid_golden {
        let e = decode_eid_u64(n, 0).unwrap();
        let e_fast = decode_eid_u64_fast(n, 0).unwrap();
        assert_eq!(e, e_fast);
        assert_eq!(format_expr(&e, 0), expected_fmt);
        assert_eq!(encode_eid(&e, 0).unwrap(), BigUint::from(n));
    }

    // Nat(c) == 3*c + 2 law at context = 0
    for c in [0u64, 1, 2, 7, 42, 1_000_000] {
        let eid = BigUint::from(3 * c + 2);
        let e = decode_eid(&eid, 0).unwrap();
        assert_eq!(e, nat_expr(BigUint::from(c)));
        assert_eq!(encode_eid(&e, 0).unwrap(), eid);
    }

    // fid-v1 golden table & 8*eid embedding law
    let f0 = decode_fid_u64(0, 0).unwrap();
    assert_eq!((f0.arity, f0.assigns.len(), f0.returns.len()), (0, 0, 1));
    assert_eq!(f0.returns[0], decode_eid_u64(0, 0).unwrap());

    let f1 = decode_fid_u64(1, 0).unwrap();
    assert_eq!((f1.arity, f1.assigns.len(), f1.returns.len()), (1, 0, 1));

    let f2 = decode_fid_u64(2, 0).unwrap();
    assert_eq!((f2.arity, f2.assigns.len(), f2.returns.len()), (0, 1, 1));
    assert_eq!(encode_eid(&lower_single_output(&f2).unwrap(), 0).unwrap(), BigUint::from(1u32));

    let f4 = decode_fid_u64(4, 0).unwrap();
    assert_eq!((f4.arity, f4.assigns.len(), f4.returns.len()), (0, 0, 2));

    for eid in 0u64..128 {
        let f = decode_fid_u64(8 * eid, 0).unwrap();
        assert_eq!((f.arity, f.assigns.len(), f.returns.len()), (0, 0, 1));
        assert_eq!(f.returns[0], decode_eid_u64(eid, 0).unwrap());
        assert_eq!(encode_fid(&f, 0).unwrap(), BigUint::from(8 * eid));
    }

    // peid-v1 & pfid-v1 golden vectors & even-number embedding law
    let pe0 = decode_peid_u64(0).unwrap();
    assert!(pe0.pids.is_empty());
    assert_eq!(format_expr(&pe0.expr, 0), "λv0. v0");
    assert_eq!(format_bridged_expr(&pe0), "(v0) => v0");

    let pe1 = decode_peid_u64(1).unwrap();
    assert_eq!(pe1.pids, vec![BigUint::one()]);
    assert_eq!(pe1.expr, var_expr(0, 0));
    assert_eq!(format_bridged_expr(&pe1), "[P0=PID(1)] P0");
    assert_eq!(encode_peid(&pe1).unwrap(), BigUint::one());

    let pf0 = decode_pfid_u64(0).unwrap();
    assert!(pf0.pids.is_empty());
    assert_eq!(pf0.func, f0);
    assert_eq!(encode_pfid(&pf0).unwrap(), BigUint::from(0u32));

    let pf1 = decode_pfid_u64(1).unwrap();
    assert_eq!(pf1.pids, vec![BigUint::one()]);
    assert_eq!(encode_pfid(&pf1).unwrap(), BigUint::one());

    for n in 0u64..512 {
        let bn = BigUint::from(n);
        let be = BridgedExpr { pids: vec![], expr: decode_eid(&bn, 0).unwrap() };
        assert_eq!(encode_peid(&be).unwrap(), &bn << 1);
        let bf = BridgedFunc { pids: vec![], func: decode_fid(&bn, 0).unwrap() };
        assert_eq!(encode_pfid(&bf).unwrap(), &bn << 1);
    }
}

#[test]
fn large_256bit_roundtrips_all_codecs() {
    let one = BigUint::one();
    let max_256 = (&one << 256usize) - 1u32;
    let hi_255 = &one << 255usize;
    let mixed_256 = &hi_255
        + (BigUint::from(0x2468_ACE0_1357_9BDFu64) << 128usize)
        + (BigUint::from(0x55AA_33CC_0F0F_F0F0u64) << 64usize)
        + BigUint::from(0x1020_3040_5060_7080u64);
    let samples = [
        &hi_255 + BigUint::from(0x0123_4567_89AB_CDEFu64),
        &hi_255 + BigUint::from(0xFEDC_BA98_7654_3210u64),
        mixed_256.clone(),
        &mixed_256 + 1u32,
        &mixed_256 + 2u32,
        &mixed_256 + 3u32,
        &mixed_256 + 4u32,
        &mixed_256 + 5u32,
    ];
    for n in &samples {
        assert_eq!(n.bits(), 256);
    }

    // All-1s 256-bit integer requests >= 2^255 PIDs/arity via Elias-gamma => clean DepthOverflow
    assert_eq!(decode_peid(&max_256), Err(CodecError::DepthOverflow));
    assert_eq!(decode_pfid(&max_256), Err(CodecError::DepthOverflow));

    for n in &samples {
        for ctx in [0u64, 3] {
            let expr = decode_eid(n, ctx).unwrap();
            assert_eq!(&encode_eid(&expr, ctx).unwrap(), n);
            let func = decode_fid(n, ctx).unwrap();
            assert_eq!(&encode_fid(&func, ctx).unwrap(), n);
        }
        let be = decode_peid(n).unwrap();
        assert_eq!(&encode_peid(&be).unwrap(), n);
        let bf = decode_pfid(n).unwrap();
        assert_eq!(&encode_pfid(&bf).unwrap(), n);
    }

    // 256-bit Nat leaves and 256-bit PID table roundtrip
    let huge_nat = (&one << 255usize) + BigUint::from(987_654_321u64);
    let pid1 = (&one << 250usize) + 17u32;
    let pid2 = &pid1 + 1u32;
    let pid3 = (&one << 256usize) - 42u32;
    let pids = vec![BigUint::one(), pid1, pid2, pid3];

    let bridged_e = BridgedExpr {
        pids: pids.clone(),
        expr: app_expr(var_expr(0, 3), nat_expr(huge_nat.clone())),
    };
    let peid = encode_peid(&bridged_e).unwrap();
    assert_eq!(decode_peid(&peid).unwrap(), bridged_e);

    let bridged_f = BridgedFunc {
        pids,
        func: Func {
            arity: 2,
            assigns: vec![app_expr(var_expr(0, 0), nat_expr(huge_nat))],
            returns: vec![var_expr(0, 6), var_expr(0, 4)],
        },
    };
    let pfid = encode_pfid(&bridged_f).unwrap();
    assert_eq!(decode_pfid(&pfid).unwrap(), bridged_f);

    // Invalid PID tables remain rejected
    assert_eq!(
        encode_peid(&BridgedExpr { pids: vec![BigUint::from(5u32), BigUint::from(5u32)], expr: var_expr(0, 0) }),
        Err(CodecError::InvalidPidTable),
    );
}

#[test]
fn gamma_ge_8_edge_cases() {
    let huge_nat = (BigUint::one() << 255usize) + 1337u32;

    for k in [7u64, 8, 9, 12, 16, 31, 64, 128] {
        let leaves = [
            NodeKind::Var(0),
            NodeKind::Var(k - 1),
            NodeKind::Nat(BigUint::from(0u32)),
            NodeKind::Nat(BigUint::from(42u32)),
            NodeKind::Nat(huge_nat.clone()),
        ];
        for kind in leaves {
            // Terminal k >= 8
            let term = Expr { nodes: vec![Node { k, kind: kind.clone() }] };
            let eid = encode_eid(&term, 0).unwrap();
            assert_eq!(decode_eid(&eid, 0).unwrap(), term);
            if let Some(eid64) = eid.to_u64() {
                assert_eq!(decode_eid_u64_fast(eid64, 0).unwrap(), term);
            }

            // Non-terminal left child with k >= 8
            let app_left = app_expr(term.clone(), nat_expr(BigUint::from(9u32)));
            let al_eid = encode_eid(&app_left, 0).unwrap();
            assert_eq!(decode_eid(&al_eid, 0).unwrap(), app_left);
            if let Some(al64) = al_eid.to_u64() {
                assert_eq!(decode_eid_u64_fast(al64, 0).unwrap(), app_left);
            }

            // Non-terminal right child with k >= 8
            let app_right = app_expr(var_expr(1, 0), term.clone());
            let ar_eid = encode_eid(&app_right, 0).unwrap();
            assert_eq!(decode_eid(&ar_eid, 0).unwrap(), app_right);

            // Outer App node itself has k >= 8
            let packed_app = Expr {
                nodes: vec![
                    Node { k, kind: NodeKind::App { right: 2 } },
                    Node { k: 0, kind: NodeKind::Var(k - 1) },
                    Node { k: 0, kind },
                ],
            };
            let pa_eid = encode_eid(&packed_app, 0).unwrap();
            assert_eq!(decode_eid(&pa_eid, 0).unwrap(), packed_app);

            // Wrapped inside peid-v1 and fid-v1
            let be = BridgedExpr {
                pids: vec![BigUint::from(3u32), BigUint::from(11u32)],
                expr: Expr {
                    nodes: vec![
                        Node { k, kind: NodeKind::App { right: 2 } },
                        Node { k: 0, kind: NodeKind::Var(0) },
                        Node { k: 0, kind: NodeKind::Var(k + 1) },
                    ],
                },
            };
            let peid = encode_peid(&be).unwrap();
            assert_eq!(decode_peid(&peid).unwrap(), be);

            let func = Func { arity: 1, assigns: vec![], returns: vec![packed_app] };
            let fid = encode_fid(&func, 0).unwrap();
            assert_eq!(decode_fid(&fid, 0).unwrap(), func);
        }
    }
}

#[test]
fn affine_progression_theorem_eid_and_peid() {
    // eid-v1 affine progression for multiple fixed left subtrees (including GAMMA >= 8)
    let left_cases = [
        nat_expr(BigUint::from(5u32)),
        decode_eid_u64(0, 0).unwrap(),
        decode_eid_u64(6, 0).unwrap(),
        var_expr(10, 9),
    ];
    let big_t = (BigUint::one() << 255usize) + 123_456_789u64;

    for left in &left_cases {
        let f_of = |t: &BigUint| -> BigUint {
            let rhs = decode_eid(t, 0).unwrap();
            encode_eid(&app_expr(left.clone(), rhs), 0).unwrap()
        };
        let a = f_of(&BigUint::from(0u32));
        let b = f_of(&BigUint::from(1u32)) - &a;
        assert!(b > BigUint::from(0u32));
        for t in 0u64..64 {
            let bt = BigUint::from(t);
            assert_eq!(f_of(&bt), &a + &b * &bt);
        }
        assert_eq!(f_of(&big_t), &a + &b * &big_t);
    }

    // peid-v1 affine progression with fixed non-empty PID tables
    let pid_tables = [
        vec![BigUint::from(1u32)],
        vec![BigUint::from(3u32), BigUint::from(17u32), BigUint::from(1_000u32)],
        vec![(BigUint::one() << 128usize) + 7u32, (BigUint::one() << 200usize) + 99u32],
    ];
    for pids in &pid_tables {
        let ctx = pids.len() as u64;
        let left = app_expr(var_expr(0, 0), nat_expr(BigUint::from(7u32)));
        let g_of = |t: &BigUint| -> BigUint {
            let rhs = decode_eid(t, ctx).unwrap();
            encode_peid(&BridgedExpr { pids: pids.clone(), expr: app_expr(left.clone(), rhs) }).unwrap()
        };
        let a = g_of(&BigUint::from(0u32));
        let b = g_of(&BigUint::from(1u32)) - &a;
        assert!(b > BigUint::from(0u32));
        for t in 0u64..64 {
            let bt = BigUint::from(t);
            assert_eq!(g_of(&bt), &a + &b * &bt);
        }
        assert_eq!(g_of(&big_t), &a + &b * &big_t);
    }
}

#[test]
fn eid_lid_exact_roundtrip_5000() {
    for ctx in [0u64, 1] {
        for lid in 0u64..5_000 {
            let rank = Rank::from(lid);
            let eid = lid_to_eid(&rank, ctx).unwrap();
            let back = eid_to_lid(&eid, ctx, &mut NatToLimb::Reject).unwrap();
            assert_eq!(back, rank, "roundtrip mismatch at ctx={ctx}, lid={lid}");
        }
    }

    // Nat rejection vs Unfold / BalancedBinary / AbstractAsFree sanity
    assert_eq!(
        eid_to_lid(&BigUint::from(2u32), 0, &mut NatToLimb::Reject),
        Err(InteropError::NatRejected),
    );
    let unfold_lid = eid_to_lid(&BigUint::from(8u32), 0, &mut NatToLimb::Unfold { max_nat: 8 }).unwrap();
    let bal_lid = eid_to_lid(&BigUint::from(8u32), 0, &mut NatToLimb::BalancedBinary).unwrap();
    assert_eq!(unfold_lid, bal_lid); // Nat(2) unfolds identically in Unfold and BalancedBinary

    let huge = (BigUint::one() << 255usize) + 5u32;
    let expr = app_expr(var_expr(0, 0), nat_expr(huge.clone()));
    let mut table = Vec::new();
    let nodes = pimp_to_limb_nodes(
        &expr,
        1,
        &mut NatToLimb::AbstractAsFree { nat_table: &mut table, base_level: 1 },
    )
    .unwrap();
    assert_eq!(table, vec![huge]);
    assert_eq!(substitute_abstracted_nats(&pimp_codec::limb_nodes_to_pimp(&nodes), 1, &table), expr);
}
