//! Exact `eid-v1`, `fid-v1`, `peid-v1`, and `pfid-v1` bijective codecs for Pimp.
//!
//! Zero floating-point arithmetic (`0` floats). `wasm32`-clean.

pub mod bridged_compile;
pub mod eid;
pub mod eid_u64;
pub mod fid;
pub mod fmt;
pub mod gamma;
pub mod interop;
pub mod peid;
pub mod pid_compile;
pub mod pid_compile_opt;
pub mod slice;

pub use bridged_compile::{
    fid_to_limb_nodes, peid_to_lid, peid_to_lid_with, peid_to_limb_nodes, peid_to_limb_nodes_with,
    pfid_to_lid, pfid_to_lid_with, pfid_to_limb_nodes, pfid_to_limb_nodes_with,
};
pub use eid::{
    decode_eid, decode_eid_u64, encode_eid, CodecError, Expr, Node, NodeKind, EID_FORMAT_ID, GAMMA,
};
pub use eid_u64::{decode_eid_u64_fast, encode_eid_u64};
pub use fid::{
    decode_fid, decode_fid_u64, encode_fid, lower_single_output, peek_fid_u64, FidHeader, Func,
    FID_FORMAT_ID,
};
pub use fmt::{
    format_bridged_expr, format_bridged_func, format_expr, format_expr_js, format_func,
    format_func_js,
};
pub use gamma::{
    gamma_decode, gamma_decode_u64, gamma_encode, gamma_encode_u64, gamma_encode_u64_only,
};
pub use interop::{
    eid_to_lid, lid_to_eid, limb_nodes_to_pimp, pimp_to_limb_nodes, substitute_abstracted_nats,
    InteropError, NatToLimb,
};
pub use peid::{
    decode_peid, decode_peid_u64, decode_pfid, decode_pfid_u64, encode_peid, encode_pfid,
    peek_peid_eid_u64, peek_peid_u64, BridgedExpr, BridgedFunc, PeidHeader, PEID_FORMAT_ID,
    PFID_FORMAT_ID,
};
pub use pid_compile::{
    blind_nodes_to_limb_nodes, blind_nodes_to_limb_nodes_with, pid_to_lid, pid_to_lid_with,
    pid_to_limb_nodes, pid_to_limb_nodes_with, PidCompileOpts,
};
pub use slice::PidSlice;

#[cfg(test)]
mod tests {
    use super::*;
    use num_bigint::BigUint;
    use num_traits::{One, ToPrimitive};

    #[test]
    fn gamma_bijection_exhaustive() {
        for n in 0u64..20_000 {
            let bn = BigUint::from(n);
            let (v, r) = gamma_decode(&bn);
            assert_eq!(gamma_encode(&v, &r), bn);
            let (v64, r64) = gamma_decode_u64(n);
            assert_eq!(BigUint::from(v64), v);
            assert_eq!(BigUint::from(r64), r);
            assert_eq!(gamma_encode_u64(v64, &r), bn);
        }
    }

    #[test]
    fn eid_golden_vectors_and_roundtrip() {
        assert_eq!(format_expr(&decode_eid_u64(0, 0).unwrap(), 0), "λv0. v0");
        assert_eq!(
            format_expr(&decode_eid_u64(1, 0).unwrap(), 0),
            "(λv0. v0) (λv0. v0)"
        );
        assert_eq!(format_expr(&decode_eid_u64(2, 0).unwrap(), 0), "0");
        assert_eq!(
            format_expr(&decode_eid_u64(3, 0).unwrap(), 0),
            "λv0. λv1. v0"
        );
        assert_eq!(format_expr(&decode_eid_u64(5, 0).unwrap(), 0), "1");
        assert_eq!(format_expr(&decode_eid_u64(6, 0).unwrap(), 0), "λv0. v0 v0");
        assert_eq!(format_expr(&decode_eid_u64(7, 0).unwrap(), 0), "0 (λv0. v0)");
        assert_eq!(format_expr(&decode_eid_u64(8, 0).unwrap(), 0), "2");

        for n in 0u64..15_000 {
            let bn = BigUint::from(n);
            let expr = decode_eid(&bn, 0).unwrap();
            assert_eq!(encode_eid(&expr, 0).unwrap(), bn);
        }
        // Open context roundtrip (prepares v0.2 context = 1)
        for n in 0u64..5_000 {
            let bn = BigUint::from(n);
            let expr = decode_eid(&bn, 1).unwrap();
            assert_eq!(encode_eid(&expr, 1).unwrap(), bn);
        }
    }

    #[test]
    fn eid_u64_fast_matches_bigint_exhaustive() {
        for context in [0u64, 1] {
            for n in 0u64..20_000 {
                let fast = decode_eid_u64_fast(n, context).unwrap();
                let slow = decode_eid(&BigUint::from(n), context).unwrap();
                assert_eq!(fast, slow, "mismatch at n={n}, context={context}");
            }
        }
        // Large u64 edge cases including u64::MAX
        for n in [
            u64::MAX,
            u64::MAX - 1,
            u64::MAX / 2,
            1u64 << 63,
            (1u64 << 62) - 1,
            0xDEAD_BEEF_CAFE_BABEu64,
        ] {
            for context in [0u64, 1, 7] {
                let fast = decode_eid_u64_fast(n, context).unwrap();
                let slow = decode_eid(&BigUint::from(n), context).unwrap();
                assert_eq!(fast, slow);
                assert_eq!(encode_eid(&fast, context).unwrap(), BigUint::from(n));
            }
        }
        // GAMMA >= 8 terminal & non-terminal cases fitting in u64
        for k in [8u64, 9, 12, 16, 25] {
            for kind in [
                NodeKind::Var(0),
                NodeKind::Var(k - 1),
                NodeKind::Nat(BigUint::from(0u32)),
                NodeKind::Nat(BigUint::from(13u32)),
            ] {
                let expr = Expr {
                    nodes: vec![Node { k, kind: kind.clone() }],
                };
                let eid_big = encode_eid(&expr, 0).unwrap();
                if let Some(eid64) = eid_big.to_u64() {
                    assert_eq!(decode_eid_u64_fast(eid64, 0).unwrap(), expr);
                    assert_eq!(decode_eid(&eid_big, 0).unwrap(), expr);
                }

                let app_expr = Expr {
                    nodes: vec![
                        Node { k: 0, kind: NodeKind::App { right: 2 } },
                        Node { k, kind },
                        Node { k: 0, kind: NodeKind::Nat(BigUint::from(3u32)) },
                    ],
                };
                let app_big = encode_eid(&app_expr, 0).unwrap();
                if let Some(app64) = app_big.to_u64() {
                    assert_eq!(decode_eid_u64_fast(app64, 0).unwrap(), app_expr);
                    assert_eq!(decode_eid(&app_big, 0).unwrap(), app_expr);
                }
            }
        }
        // Depth overflow parity at context = u64::MAX
        assert_eq!(
            decode_eid_u64_fast(u64::MAX, u64::MAX),
            Err(CodecError::DepthOverflow)
        );
        assert_eq!(
            decode_eid(&BigUint::from(u64::MAX), u64::MAX),
            Err(CodecError::DepthOverflow)
        );
    }

    #[test]
    fn eid_encode_validates_app_right_pointers() {
        let bad = Expr {
            nodes: vec![
                Node { k: 0, kind: NodeKind::App { right: 99 } },
                Node { k: 0, kind: NodeKind::Nat(BigUint::from(1u32)) },
                Node { k: 0, kind: NodeKind::Nat(BigUint::from(2u32)) },
            ],
        };
        assert_eq!(encode_eid(&bad, 0), Err(CodecError::InvalidAppRight));

        // Nested App with wrong outer right pointer
        let bad_nested = Expr {
            nodes: vec![
                Node { k: 0, kind: NodeKind::App { right: 3 } }, // should be 4
                Node { k: 0, kind: NodeKind::App { right: 3 } },
                Node { k: 0, kind: NodeKind::Nat(BigUint::from(0u32)) },
                Node { k: 0, kind: NodeKind::Nat(BigUint::from(1u32)) },
                Node { k: 0, kind: NodeKind::Nat(BigUint::from(2u32)) },
            ],
        };
        assert_eq!(encode_eid(&bad_nested, 0), Err(CodecError::InvalidAppRight));
    }

    #[test]
    fn eid_gamma_run_terminal_and_nonterminal() {
        for k in [7u64, 8, 9, 15, 25] {
            for kind in [
                NodeKind::Var(0),
                NodeKind::Var(k - 1),
                NodeKind::Nat(BigUint::from(0u32)),
                NodeKind::Nat(BigUint::from(42u32)),
            ] {
                let expr = Expr {
                    nodes: vec![Node {
                        k,
                        kind: kind.clone(),
                    }],
                };
                let eid = encode_eid(&expr, 0).unwrap();
                assert_eq!(decode_eid(&eid, 0).unwrap(), expr);

                let app_expr = Expr {
                    nodes: vec![
                        Node {
                            k: 0,
                            kind: NodeKind::App { right: 2 },
                        },
                        Node { k, kind },
                        Node {
                            k: 0,
                            kind: NodeKind::Nat(BigUint::from(9u32)),
                        },
                    ],
                };
                let app_eid = encode_eid(&app_expr, 0).unwrap();
                assert_eq!(decode_eid(&app_eid, 0).unwrap(), app_expr);
            }

            let packed_app = Expr {
                nodes: vec![
                    Node {
                        k,
                        kind: NodeKind::App { right: 2 },
                    },
                    Node {
                        k: 0,
                        kind: NodeKind::Var(0),
                    },
                    Node {
                        k: 0,
                        kind: NodeKind::Nat(BigUint::from(7u32)),
                    },
                ],
            };
            let eid = encode_eid(&packed_app, 0).unwrap();
            assert_eq!(decode_eid(&eid, 0).unwrap(), packed_app);
        }
    }

    #[test]
    fn eid_affine_progression_theorem() {
        let f_of = |t: u64| -> BigUint {
            let rhs = decode_eid_u64(t, 0).unwrap();
            let mut nodes = vec![
                Node {
                    k: 0,
                    kind: NodeKind::App { right: 2 },
                },
                Node {
                    k: 0,
                    kind: NodeKind::Nat(BigUint::from(5u32)),
                },
            ];
            for mut n in rhs.nodes {
                if let NodeKind::App { right } = &mut n.kind {
                    *right += 2;
                }
                nodes.push(n);
            }
            encode_eid(&Expr { nodes }, 0).unwrap()
        };
        let a = f_of(0);
        let b = f_of(1) - &a;
        assert!(b > BigUint::from(0u32));
        for t in 2u64..50 {
            assert_eq!(f_of(t), &a + &b * BigUint::from(t));
        }
    }

    #[test]
    fn fid_golden_vectors_and_roundtrip() {
        let f0 = decode_fid_u64(0, 0).unwrap();
        assert_eq!((f0.arity, f0.assigns.len(), f0.returns.len()), (0, 0, 1));
        let f1 = decode_fid_u64(1, 0).unwrap();
        assert_eq!((f1.arity, f1.assigns.len(), f1.returns.len()), (1, 0, 1));
        let f2 = decode_fid_u64(2, 0).unwrap();
        assert_eq!((f2.arity, f2.assigns.len(), f2.returns.len()), (0, 1, 1));
        let f4 = decode_fid_u64(4, 0).unwrap();
        assert_eq!((f4.arity, f4.assigns.len(), f4.returns.len()), (0, 0, 2));

        for eid in 0u64..100 {
            let f = decode_fid_u64(8 * eid, 0).unwrap();
            assert_eq!(f.arity, 0);
            assert!(f.assigns.is_empty());
            assert_eq!(f.returns.len(), 1);
            assert_eq!(f.returns[0], decode_eid_u64(eid, 0).unwrap());
        }

        for n in 0u64..15_000 {
            let bn = BigUint::from(n);
            let func = decode_fid(&bn, 0).unwrap();
            assert_eq!(encode_fid(&func, 0).unwrap(), bn);
        }
    }

    #[test]
    fn lower_single_output_preserves_roundtrip_and_hardening() {
        let f2 = decode_fid_u64(2, 0).unwrap();
        let lowered = lower_single_output(&f2).unwrap();
        let eid = encode_eid(&lowered, 0).unwrap();
        assert_eq!(eid, BigUint::from(1u32));

        // Empty return expression returns None
        let empty_ret = Func {
            arity: 0,
            assigns: vec![],
            returns: vec![Expr { nodes: vec![] }],
        };
        assert_eq!(lower_single_output(&empty_ret), None);

        // Empty assign expression returns None
        let empty_assign = Func {
            arity: 0,
            assigns: vec![Expr { nodes: vec![] }],
            returns: vec![decode_eid_u64(0, 1).unwrap()],
        };
        assert_eq!(lower_single_output(&empty_assign), None);

        // Overflowing k + arity returns None instead of panicking/wrapping
        let overflow_arity = Func {
            arity: 1,
            assigns: vec![],
            returns: vec![Expr {
                nodes: vec![Node {
                    k: u64::MAX,
                    kind: NodeKind::Var(0),
                }],
            }],
        };
        assert_eq!(lower_single_output(&overflow_arity), None);
    }

    #[test]
    fn peid_and_pfid_roundtrip_and_laws() {
        assert_eq!(PEID_FORMAT_ID, "peid-v1");
        assert_eq!(PFID_FORMAT_ID, "pfid-v1");

        // Law: PEID(1) == ([1], Var(0))
        let pe1 = decode_peid_u64(1).unwrap();
        assert_eq!(pe1.pids, vec![BigUint::one()]);
        assert_eq!(
            pe1.expr,
            Expr {
                nodes: vec![Node {
                    k: 0,
                    kind: NodeKind::Var(0),
                }]
            }
        );
        assert_eq!(encode_peid(&pe1).unwrap(), BigUint::one());

        // Law: PEID([], E) == 2 * EID(E) and PFID([], F) == 2 * FID(F)
        for n in 0u64..500 {
            let bn = BigUint::from(n);
            let expr = decode_eid(&bn, 0).unwrap();
            let peid = encode_peid(&BridgedExpr {
                pids: vec![],
                expr,
            })
            .unwrap();
            assert_eq!(peid, &bn * 2u32);

            let func = decode_fid(&bn, 0).unwrap();
            let pfid = encode_pfid(&BridgedFunc {
                pids: vec![],
                func,
            })
            .unwrap();
            assert_eq!(pfid, &bn * 2u32);
        }

        // Bijective roundtrip on 0..15_000 for both peid-v1 and pfid-v1
        for n in 0u64..15_000 {
            let bn = BigUint::from(n);
            let be = decode_peid(&bn).unwrap();
            assert_eq!(encode_peid(&be).unwrap(), bn);
            let bf = decode_pfid(&bn).unwrap();
            assert_eq!(encode_pfid(&bf).unwrap(), bn);
        }

        // Multi-PID sorted gap encoding including 200-bit PIDs
        let big1 = (BigUint::one() << 200usize) + 7u32;
        let big2 = &big1 + 1u32;
        let big3 = (BigUint::one() << 210usize) + 999_999u32;
        let pids = vec![BigUint::from(1u32), BigUint::from(42u32), big1, big2, big3];
        let be = BridgedExpr {
            pids: pids.clone(),
            expr: decode_eid_u64(1234, pids.len() as u64).unwrap(),
        };
        let encoded_be = encode_peid(&be).unwrap();
        assert_eq!(decode_peid(&encoded_be).unwrap(), be);

        let bf = BridgedFunc {
            pids: pids.clone(),
            func: decode_fid_u64(777, pids.len() as u64).unwrap(),
        };
        let encoded_bf = encode_pfid(&bf).unwrap();
        assert_eq!(decode_pfid(&encoded_bf).unwrap(), bf);

        // Invalid PID tables rejected
        let valid_expr = decode_eid_u64(0, 2).unwrap();
        for bad_pids in [
            vec![BigUint::from(0u32)],
            vec![BigUint::from(0u32), BigUint::from(1u32)],
            vec![BigUint::from(2u32), BigUint::from(2u32)],
            vec![BigUint::from(5u32), BigUint::from(3u32)],
        ] {
            assert_eq!(
                encode_peid(&BridgedExpr {
                    pids: bad_pids.clone(),
                    expr: valid_expr.clone(),
                }),
                Err(CodecError::InvalidPidTable)
            );
            assert_eq!(
                encode_pfid(&BridgedFunc {
                    pids: bad_pids,
                    func: decode_fid_u64(0, 2).unwrap(),
                }),
                Err(CodecError::InvalidPidTable)
            );
        }
    }

    #[test]
    fn js_and_bridged_formatters() {
        assert_eq!(format_expr_js(&decode_eid_u64(0, 0).unwrap(), 0), "(v0) => v0");
        assert_eq!(
            format_expr_js(&decode_eid_u64(1, 0).unwrap(), 0),
            "((v0) => v0)((v0) => v0)"
        );
        assert_eq!(
            format_expr_js(&decode_eid_u64(3, 0).unwrap(), 0),
            "(v0, v1) => v0"
        );
        assert_eq!(
            format_expr_js(&decode_eid_u64(4, 0).unwrap(), 0),
            "((v0) => v0)((v0) => v0, (v0) => v0)"
        );

        // FID 2 avoids shadowing v0 in assigns: a0 = (v0) => v0; return a0
        let f2_js = format_func_js(&decode_fid_u64(2, 0).unwrap(), 0);
        assert_eq!(f2_js, "function() {\n    a0 = (v0) => v0\n    return a0\n}");

        // Bridged expr & func with PIDs
        let pe1 = decode_peid_u64(1).unwrap();
        assert_eq!(format_bridged_expr(&pe1), "[P0=PID(1)] P0");
        let bf = BridgedFunc {
            pids: vec![BigUint::from(5u32)],
            func: Func {
                arity: 1,
                assigns: vec![Expr {
                    nodes: vec![
                        Node { k: 0, kind: NodeKind::App { right: 2 } },
                        Node { k: 0, kind: NodeKind::Var(0) },
                        Node { k: 0, kind: NodeKind::Var(1) },
                    ],
                }],
                returns: vec![Expr {
                    nodes: vec![Node { k: 0, kind: NodeKind::Var(2) }],
                }],
            },
        };
        assert_eq!(
            format_bridged_func(&bf),
            "[P0=PID(5)]\nfunction(x0) {\n    a0 = P0(x0)\n    return a0\n}"
        );
    }
}
