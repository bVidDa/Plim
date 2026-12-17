//! Integration tests for v0.6.0 codec additions:
//! `gamma_encode_u64_only`, `encode_eid_u64`, `peek_fid_u64`, `peek_peid_u64`,
//! `peek_peid_eid_u64`, and `PidSlice`. Zero floats.

use num_bigint::BigUint;
use num_traits::{One, ToPrimitive};
use pimp_codec::{
    decode_eid, decode_eid_u64_fast, decode_fid_u64, decode_peid, decode_peid_u64, encode_eid,
    encode_eid_u64, encode_peid, gamma_decode_u64, gamma_encode, gamma_encode_u64_only,
    peek_fid_u64, peek_peid_eid_u64, peek_peid_u64, BridgedExpr, Expr, FidHeader, Node, NodeKind,
    PeidHeader, PidSlice,
};

#[test]
fn gamma_encode_u64_only_parity_and_overflow_guards() {
    for n in 0u64..20_000 {
        let (v, r) = gamma_decode_u64(n);
        assert_eq!(gamma_encode_u64_only(v, r), Some(n));
    }
    let cases = [
        (0u64, 0u64),
        (0, u64::MAX / 2),
        (0, (u64::MAX / 2) + 1),
        (0, u64::MAX),
        (u64::MAX, 0),
        (u64::MAX, 1),
        (u64::MAX - 1, 0),
        (1, 0),
        (1, 1 << 60),
        (1, 1 << 61),
        (1 << 32, u64::MAX),
        ((1 << 31) - 1, 1),
        ((1 << 32) - 1, 0),
        ((1 << 32) - 1, 1),
        (1 << 40, u64::MAX),
    ];
    for (v, r) in cases {
        let expected = gamma_encode(&BigUint::from(v), &BigUint::from(r)).to_u64();
        assert_eq!(
            gamma_encode_u64_only(v, r),
            expected,
            "mismatch for val={v}, rem={r}"
        );
    }
    assert_eq!(gamma_encode_u64_only(u64::MAX, 0), Some(u64::MAX));
}

#[test]
fn encode_eid_u64_exhaustive_parity_and_overflow() {
    for context in [0u64, 1] {
        for n in 0u64..20_000 {
            let expr = decode_eid_u64_fast(n, context).unwrap();
            assert_eq!(encode_eid_u64(&expr, context), Some(n));
        }
    }
    for n in [
        u64::MAX,
        u64::MAX - 1,
        u64::MAX / 2,
        1u64 << 63,
        (1u64 << 62) - 1,
        0xDEAD_BEEF_CAFE_BABEu64,
    ] {
        for context in [0u64, 1, 7] {
            let expr = decode_eid_u64_fast(n, context).unwrap();
            assert_eq!(encode_eid_u64(&expr, context), Some(n));
            assert_eq!(encode_eid(&expr, context).unwrap(), BigUint::from(n));
        }
    }
    let huge_nat = Expr {
        nodes: vec![Node {
            k: 0,
            kind: NodeKind::Nat(BigUint::one() << 70usize),
        }],
    };
    assert!(encode_eid(&huge_nat, 0).unwrap().to_u64().is_none());
    assert_eq!(encode_eid_u64(&huge_nat, 0), None);

    let big_packed = Expr {
        nodes: vec![Node {
            k: 40,
            kind: NodeKind::Nat(BigUint::from(12345u32)),
        }],
    };
    let big_eid = encode_eid(&big_packed, 0).unwrap();
    assert_eq!(encode_eid_u64(&big_packed, 0), big_eid.to_u64());
    assert_eq!(decode_eid(&big_eid, 0).unwrap(), big_packed);

    assert_eq!(encode_eid_u64(&Expr { nodes: vec![] }, 0), None);
    assert_eq!(
        encode_eid_u64(
            &Expr {
                nodes: vec![Node {
                    k: 0,
                    kind: NodeKind::Var(0)
                }]
            },
            0
        ),
        None
    );
    assert_eq!(
        encode_eid_u64(
            &Expr {
                nodes: vec![
                    Node {
                        k: 0,
                        kind: NodeKind::App { right: 99 }
                    },
                    Node {
                        k: 0,
                        kind: NodeKind::Nat(BigUint::from(0u32))
                    },
                    Node {
                        k: 0,
                        kind: NodeKind::Nat(BigUint::from(1u32))
                    },
                ]
            },
            0
        ),
        None
    );
}

#[test]
fn fid_and_peid_o1_header_peeks_parity_and_no_oom() {
    for n in 0u64..10_000 {
        let f = decode_fid_u64(n, 0).unwrap();
        let fh = peek_fid_u64(n);
        assert_eq!(fh.arity, f.arity);
        assert_eq!(fh.assigns, f.assigns.len() as u64);
        assert_eq!(fh.returns, f.returns.len() as u64);

        let be = decode_peid_u64(n).unwrap();
        let ph = peek_peid_u64(n);
        assert_eq!(ph.num_pids, be.pids.len() as u64);
        let expected_eid = encode_eid_u64(&be.expr, ph.num_pids).unwrap();
        assert_eq!(peek_peid_eid_u64(n), Some((ph.num_pids, expected_eid)));
    }
    assert_eq!(
        peek_fid_u64(524_286),
        FidHeader {
            arity: 0,
            assigns: 262_143,
            returns: 1,
            body_cursor: 0,
        }
    );
    assert_eq!(
        peek_fid_u64(524_287),
        FidHeader {
            arity: 524_287,
            assigns: 0,
            returns: 1,
            body_cursor: 0,
        }
    );
    assert_eq!(
        peek_fid_u64(u64::MAX),
        FidHeader {
            arity: u64::MAX,
            assigns: 0,
            returns: 1,
            body_cursor: 0,
        }
    );
    assert_eq!(
        peek_peid_u64(524_286),
        PeidHeader {
            num_pids: 0,
            rest: 262_143,
        }
    );
    assert_eq!(peek_peid_eid_u64(524_286), Some((0, 262_143)));
    assert_eq!(
        peek_peid_u64(524_287),
        PeidHeader {
            num_pids: 524_287,
            rest: 0,
        }
    );
    assert_eq!(peek_peid_eid_u64(524_287), Some((524_287, 0)));
    assert_eq!(peek_peid_eid_u64(u64::MAX), Some((u64::MAX, 0)));
    assert_eq!(
        peek_peid_eid_u64(u64::MAX - 1),
        Some((0, (u64::MAX - 1) / 2))
    );
}

#[test]
fn pid_slice_large_pids_parity() {
    let big1 = (BigUint::one() << 200usize) + 7u32;
    let big2 = &big1 + 42u32;
    let slice = PidSlice::new(vec![BigUint::from(13u32), big1.clone(), big2.clone()]).unwrap();
    for eid in [0u64, 1, 7, 1234] {
        let expr = decode_eid_u64_fast(eid, 3).unwrap();
        let be = BridgedExpr {
            pids: vec![BigUint::from(13u32), big1.clone(), big2.clone()],
            expr,
        };
        let peid = encode_peid(&be).unwrap();
        assert_eq!(slice.peid_of_eid(&BigUint::from(eid)), peid);
        assert_eq!(slice.eid_of_peid(&peid), Some(BigUint::from(eid)));
        assert_eq!(decode_peid(&peid).unwrap(), be);
    }
}
