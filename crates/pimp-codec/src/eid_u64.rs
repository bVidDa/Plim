//! Pure `u64`/`u128` fast-path `eid-v1` decoder and zero-`BigUint`-cursor encoder.
//!
//! Zero floating-point arithmetic. Mirrors `eid.rs` with checked `u64`/`u128` arithmetic.

use crate::eid::{CodecError, Expr, Node, NodeKind, GAMMA};
use crate::gamma::{gamma_decode_u64, gamma_encode_u64_only};
use num_bigint::BigUint;
use num_traits::ToPrimitive;

fn decode_head_u64(n: &mut u64, depth: u64, more: bool) -> Result<Node, CodecError> {
    let mut d = depth;
    for k in 0..GAMMA {
        if more {
            let d128 = u128::from(d);
            let base = d128 + 3;
            let n128 = u128::from(*n);
            let q = (n128 / base) as u64;
            let r = n128 % base;
            if r < d128 {
                *n = q;
                return Ok(Node {
                    k,
                    kind: NodeKind::Var(r as u64),
                });
            }
            if r == d128 {
                *n = q;
                d = d.checked_add(1).ok_or(CodecError::DepthOverflow)?;
                continue;
            }
            if r == d128 + 1 {
                *n = q;
                return Ok(Node {
                    k,
                    kind: NodeKind::App { right: 0 },
                });
            }
            let (c, h) = gamma_decode_u64(q);
            *n = h;
            return Ok(Node {
                k,
                kind: NodeKind::Nat(BigUint::from(c)),
            });
        }
        if *n < d {
            let v = *n;
            *n = 0;
            return Ok(Node {
                k,
                kind: NodeKind::Var(v),
            });
        }
        let diff = *n - d;
        let q = diff / 3;
        let r = diff % 3;
        if r == 0 {
            *n = q;
            d = d.checked_add(1).ok_or(CodecError::DepthOverflow)?;
            continue;
        }
        if r == 1 {
            *n = q;
            return Ok(Node {
                k,
                kind: NodeKind::App { right: 0 },
            });
        }
        *n = 0;
        return Ok(Node {
            k,
            kind: NodeKind::Nat(BigUint::from(q)),
        });
    }

    // Run-length Elias-gamma header (`k >= GAMMA`).
    let (extra, h) = gamma_decode_u64(*n);
    let k_total = GAMMA.checked_add(extra).ok_or(CodecError::DepthOverflow)?;
    let d_inner = d.checked_add(extra).ok_or(CodecError::DepthOverflow)?;

    if more {
        let d128 = u128::from(d_inner);
        let base = d128 + 2;
        let h128 = u128::from(h);
        let q = (h128 / base) as u64;
        let r = h128 % base;
        if r < d128 {
            *n = q;
            return Ok(Node {
                k: k_total,
                kind: NodeKind::Var(r as u64),
            });
        }
        if r == d128 {
            *n = q;
            return Ok(Node {
                k: k_total,
                kind: NodeKind::App { right: 0 },
            });
        }
        let (c, h2) = gamma_decode_u64(q);
        *n = h2;
        Ok(Node {
            k: k_total,
            kind: NodeKind::Nat(BigUint::from(c)),
        })
    } else if h < d_inner {
        *n = 0;
        Ok(Node {
            k: k_total,
            kind: NodeKind::Var(h),
        })
    } else {
        let diff = h - d_inner;
        let q = diff >> 1;
        if (diff & 1) == 0 {
            *n = q;
            Ok(Node {
                k: k_total,
                kind: NodeKind::App { right: 0 },
            })
        } else {
            *n = 0;
            Ok(Node {
                k: k_total,
                kind: NodeKind::Nat(BigUint::from(q)),
            })
        }
    }
}

/// Pure `u64`/`u128` fast-path decoder for `EID`s fitting in `u64` (zero `BigUint` cursor allocs).
pub fn decode_eid_u64_fast(eid: u64, context: u64) -> Result<Expr, CodecError> {
    let mut cursor = eid;
    let mut nodes = Vec::new();
    let mut pending: Vec<(usize, u64)> = Vec::new();
    let mut d = context;
    loop {
        let more = !pending.is_empty();
        let node = decode_head_u64(&mut cursor, d, more)?;
        let idx = nodes.len();
        let is_app = matches!(node.kind, NodeKind::App { .. });
        let k = node.k;
        nodes.push(node);
        if is_app {
            d = d.checked_add(k).ok_or(CodecError::DepthOverflow)?;
            pending.push((idx, d));
        } else if let Some((parent_idx, parent_d)) = pending.pop() {
            if let NodeKind::App { right } = &mut nodes[parent_idx].kind {
                *right = idx + 1;
            }
            d = parent_d;
        } else {
            debug_assert_eq!(cursor, 0);
            return Ok(Expr { nodes });
        }
    }
}

#[inline]
fn mul_add_u64(a: u64, base: u128, digit: u128) -> Option<u64> {
    let prod = u128::from(a).checked_mul(base)?;
    let sum = prod.checked_add(digit)?;
    u64::try_from(sum).ok()
}

/// Pure `u64`/`u128` fast-path encoder for [`Expr`] (zero `BigUint` allocations).
///
/// Mirrors [`crate::eid::encode_eid`] exactly; returns `None` if `expr` is malformed or the
/// resulting `EID` exceeds `u64::MAX`.
#[must_use]
pub fn encode_eid_u64(expr: &Expr, context: u64) -> Option<u64> {
    if expr.nodes.is_empty() {
        return None;
    }
    let mut meta: Vec<(u64, bool)> = Vec::with_capacity(expr.nodes.len());
    let mut pending: Vec<(usize, u64)> = Vec::new();
    let mut d = context;
    let mut finished = false;
    for (idx, node) in expr.nodes.iter().enumerate() {
        if finished {
            return None;
        }
        let last = pending.is_empty();
        meta.push((d, last));
        if let NodeKind::App { right } = node.kind {
            d = d.checked_add(node.k)?;
            pending.push((right, d));
        } else if let Some((expected_right, parent_d)) = pending.pop() {
            if expected_right != idx + 1 {
                return None;
            }
            d = parent_d;
        } else {
            finished = true;
        }
    }
    if !finished || !pending.is_empty() {
        return None;
    }

    let mut acc = 0u64;
    for (node, (d_start, last)) in expr.nodes.iter().rev().zip(meta.into_iter().rev()) {
        let k = node.k;
        let d_inner = d_start.checked_add(k)?;
        let packed = k >= GAMMA;

        if last {
            match &node.kind {
                NodeKind::Var(v) => {
                    if *v >= d_inner {
                        return None;
                    }
                    acc = *v;
                }
                NodeKind::App { .. } => {
                    let val = if packed {
                        u128::from(d_inner) + (u128::from(acc) << 1)
                    } else {
                        u128::from(d_inner) + u128::from(acc) * 3 + 1
                    };
                    acc = u64::try_from(val).ok()?;
                }
                NodeKind::Nat(c) => {
                    let c64 = c.to_u64()?;
                    let val = if packed {
                        u128::from(d_inner) + (u128::from(c64) << 1) + 1
                    } else {
                        u128::from(d_inner) + u128::from(c64) * 3 + 2
                    };
                    acc = u64::try_from(val).ok()?;
                }
            }
        } else {
            let base = u128::from(d_inner) + if packed { 2 } else { 3 };
            match &node.kind {
                NodeKind::Var(v) => {
                    if *v >= d_inner {
                        return None;
                    }
                    acc = mul_add_u64(acc, base, u128::from(*v))?;
                }
                NodeKind::App { .. } => {
                    let digit = u128::from(d_inner) + u128::from(!packed);
                    acc = mul_add_u64(acc, base, digit)?;
                }
                NodeKind::Nat(c) => {
                    let c64 = c.to_u64()?;
                    let q = gamma_encode_u64_only(c64, acc)?;
                    let digit = u128::from(d_inner) + if packed { 1 } else { 2 };
                    acc = mul_add_u64(q, base, digit)?;
                }
            }
        }

        if packed {
            acc = gamma_encode_u64_only(k - GAMMA, acc)?;
        }

        let prefix_len = k.min(GAMMA);
        for offset in (0..prefix_len).rev() {
            let depth = d_start + offset;
            if last {
                let val = u128::from(acc) * 3 + u128::from(depth);
                acc = u64::try_from(val).ok()?;
            } else {
                let base = u128::from(depth) + 3;
                acc = mul_add_u64(acc, base, u128::from(depth))?;
            }
        }
    }

    Some(acc)
}
