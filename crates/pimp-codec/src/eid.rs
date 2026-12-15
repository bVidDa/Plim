//! Exact `eid-v1` bijection `N <-> Expr(context)`.
//!
//! Zero floating-point arithmetic. Mirrors `docs/FORMAT.md` Section 2.

use crate::gamma::{gamma_decode, gamma_decode_u64, gamma_encode, gamma_encode_u64};
use num_bigint::BigUint;
use num_integer::Integer;
use num_traits::{ToPrimitive, Zero};

/// Format identifier for canonical Pimp expressions.
pub const EID_FORMAT_ID: &str = "eid-v1";

/// Threshold for switching from prefix lambda steps to Elias-gamma lambda runs.
pub const GAMMA: u64 = 8;

/// Payload of a compressed preorder expression node.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum NodeKind {
    /// Bound variable represented by 0-based De Bruijn level (`0 <= v < depth`).
    Var(u64),
    /// Binary application `L R`; left child starts at `idx + 1`, right child at `right`.
    App { right: usize },
    /// Exact non-negative natural number constant (pure-beta Church numeral semantics).
    Nat(BigUint),
}

/// One node in a compressed preorder expression tree.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Node {
    /// Number of consecutive lambda abstractions immediately wrapping this node.
    pub k: u64,
    /// Node payload (`Var`, `App`, or `Nat`).
    pub kind: NodeKind,
}

/// A canonical Pimp expression stored as a contiguous preorder slice of [`Node`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Expr {
    pub nodes: Vec<Node>,
}

/// Errors returned when encoding malformed expression trees or overflowing `u64` binder depth.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CodecError {
    DepthOverflow,
    EmptyExpr,
    UnclosedApp,
    TrailingNodes,
    VarOutOfRange { var: u64, depth: u64 },
    EmptyReturns,
    InvalidAppRight,
    InvalidPidTable,
}

impl core::fmt::Display for CodecError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::DepthOverflow => write!(f, "binder depth exceeds u64::MAX"),
            Self::EmptyExpr => write!(f, "expression has no nodes"),
            Self::UnclosedApp => write!(f, "application tree is missing child nodes"),
            Self::TrailingNodes => write!(f, "expression contains trailing unused nodes"),
            Self::VarOutOfRange { var, depth } => {
                write!(f, "variable level {var} out of range for depth {depth}")
            }
            Self::EmptyReturns => write!(f, "function must have at least one return expression"),
            Self::InvalidAppRight => {
                write!(f, "application right-child pointer does not match subtree boundary")
            }
            Self::InvalidPidTable => {
                write!(f, "PID table must be strictly increasing positive integers")
            }
        }
    }
}

impl std::error::Error for CodecError {}

fn decode_head(n: &mut BigUint, depth: u64, more: bool) -> Result<Node, CodecError> {
    let mut d = depth;
    for k in 0..GAMMA {
        if more {
            let base = BigUint::from(u128::from(d) + 3);
            let (q, rem) = n.div_rem(&base);
            let r = rem.to_u128().ok_or(CodecError::DepthOverflow)?;
            let d128 = u128::from(d);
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
            let (c, h) = gamma_decode(&q);
            *n = h;
            return Ok(Node {
                k,
                kind: NodeKind::Nat(c),
            });
        } else {
            if let Some(v) = n.to_u64().filter(|&v| v < d) {
                *n = BigUint::zero();
                return Ok(Node {
                    k,
                    kind: NodeKind::Var(v),
                });
            }
            *n -= BigUint::from(d);
            let (q, rem) = n.div_rem(&BigUint::from(3u32));
            let r = rem.to_u8().unwrap_or(0);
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
            *n = BigUint::zero();
            return Ok(Node {
                k,
                kind: NodeKind::Nat(q),
            });
        }
    }

    // Run-length Elias-gamma header (`k >= GAMMA`).
    let (extra_big, h) = gamma_decode(n);
    let extra = extra_big.to_u64().ok_or(CodecError::DepthOverflow)?;
    let k_total = GAMMA.checked_add(extra).ok_or(CodecError::DepthOverflow)?;
    let d_inner = d.checked_add(extra).ok_or(CodecError::DepthOverflow)?;

    if more {
        let base = BigUint::from(u128::from(d_inner) + 2);
        let (q, rem) = h.div_rem(&base);
        let r = rem.to_u128().ok_or(CodecError::DepthOverflow)?;
        let d128 = u128::from(d_inner);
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
        let (c, h2) = gamma_decode(&q);
        *n = h2;
        Ok(Node {
            k: k_total,
            kind: NodeKind::Nat(c),
        })
    } else if let Some(v) = h.to_u64().filter(|&v| v < d_inner) {
        *n = BigUint::zero();
        Ok(Node {
            k: k_total,
            kind: NodeKind::Var(v),
        })
    } else {
        let diff = h - BigUint::from(d_inner);
        let r = u8::from(diff.bit(0));
        let q = diff >> 1;
        if r == 0 {
            *n = q;
            Ok(Node {
                k: k_total,
                kind: NodeKind::App { right: 0 },
            })
        } else {
            *n = BigUint::zero();
            Ok(Node {
                k: k_total,
                kind: NodeKind::Nat(q),
            })
        }
    }
}

/// Decode a single expression from `cursor`, consuming its digits.
/// When `outer_more` is `false`, `cursor` is guaranteed to become `0`.
pub(crate) fn decode_expr_stream(
    cursor: &mut BigUint,
    init_depth: u64,
    outer_more: bool,
) -> Result<Expr, CodecError> {
    let mut nodes = Vec::new();
    let mut pending: Vec<(usize, u64)> = Vec::new();
    let mut d = init_depth;
    loop {
        let more = outer_more || !pending.is_empty();
        let node = decode_head(cursor, d, more)?;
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
            return Ok(Expr { nodes });
        }
    }
}

/// Encode a single expression into `acc` (right-to-left reverse of [`decode_expr_stream`]).
pub(crate) fn encode_expr_stream(
    expr: &Expr,
    init_depth: u64,
    outer_more: bool,
    mut acc: BigUint,
) -> Result<BigUint, CodecError> {
    if expr.nodes.is_empty() {
        return Err(CodecError::EmptyExpr);
    }
    let mut meta: Vec<(u64, bool)> = Vec::with_capacity(expr.nodes.len());
    let mut pending: Vec<(usize, u64)> = Vec::new();
    let mut d = init_depth;
    let mut finished = false;
    for (idx, node) in expr.nodes.iter().enumerate() {
        if finished {
            return Err(CodecError::TrailingNodes);
        }
        let last = !(outer_more || !pending.is_empty());
        meta.push((d, last));
        if let NodeKind::App { right } = node.kind {
            d = d.checked_add(node.k).ok_or(CodecError::DepthOverflow)?;
            pending.push((right, d));
        } else if let Some((expected_right, parent_d)) = pending.pop() {
            if expected_right != idx + 1 {
                return Err(CodecError::InvalidAppRight);
            }
            d = parent_d;
        } else {
            finished = true;
        }
    }
    if !finished || !pending.is_empty() {
        return Err(CodecError::UnclosedApp);
    }

    for (node, (d_start, last)) in expr.nodes.iter().rev().zip(meta.into_iter().rev()) {
        let k = node.k;
        let d_inner = d_start.checked_add(k).ok_or(CodecError::DepthOverflow)?;
        let packed = k >= GAMMA;

        if last {
            match &node.kind {
                NodeKind::Var(v) => {
                    if *v >= d_inner {
                        return Err(CodecError::VarOutOfRange {
                            var: *v,
                            depth: d_inner,
                        });
                    }
                    acc = BigUint::from(*v);
                }
                NodeKind::App { .. } => {
                    if packed {
                        acc = BigUint::from(d_inner) + (acc << 1);
                    } else {
                        acc = BigUint::from(d_inner) + acc * 3u32 + 1u32;
                    }
                }
                NodeKind::Nat(c) => {
                    if packed {
                        acc = BigUint::from(d_inner) + (c << 1) + 1u32;
                    } else {
                        acc = BigUint::from(d_inner) + c * 3u32 + 2u32;
                    }
                }
            }
        } else {
            let base = BigUint::from(u128::from(d_inner) + if packed { 2 } else { 3 });
            match &node.kind {
                NodeKind::Var(v) => {
                    if *v >= d_inner {
                        return Err(CodecError::VarOutOfRange {
                            var: *v,
                            depth: d_inner,
                        });
                    }
                    acc = acc * base + BigUint::from(*v);
                }
                NodeKind::App { .. } => {
                    let digit = u128::from(d_inner) + u128::from(!packed);
                    acc = acc * base + BigUint::from(digit);
                }
                NodeKind::Nat(c) => {
                    let q = gamma_encode(c, &acc);
                    let digit = u128::from(d_inner) + if packed { 1 } else { 2 };
                    acc = q * base + BigUint::from(digit);
                }
            }
        }

        if packed {
            acc = gamma_encode_u64(k - GAMMA, &acc);
        }

        let prefix_len = k.min(GAMMA);
        for offset in (0..prefix_len).rev() {
            let depth = d_start + offset;
            if last {
                acc = acc * 3u32 + BigUint::from(depth);
            } else {
                let base = BigUint::from(u128::from(depth) + 3);
                acc = acc * base + BigUint::from(depth);
            }
        }
    }

    Ok(acc)
}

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
                return Ok(Node { k, kind: NodeKind::Var(r as u64) });
            }
            if r == d128 {
                *n = q;
                d = d.checked_add(1).ok_or(CodecError::DepthOverflow)?;
                continue;
            }
            if r == d128 + 1 {
                *n = q;
                return Ok(Node { k, kind: NodeKind::App { right: 0 } });
            }
            let (c, h) = gamma_decode_u64(q);
            *n = h;
            return Ok(Node { k, kind: NodeKind::Nat(BigUint::from(c)) });
        }
        if *n < d {
            let v = *n;
            *n = 0;
            return Ok(Node { k, kind: NodeKind::Var(v) });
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
            return Ok(Node { k, kind: NodeKind::App { right: 0 } });
        }
        *n = 0;
        return Ok(Node { k, kind: NodeKind::Nat(BigUint::from(q)) });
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
            return Ok(Node { k: k_total, kind: NodeKind::Var(r as u64) });
        }
        if r == d128 {
            *n = q;
            return Ok(Node { k: k_total, kind: NodeKind::App { right: 0 } });
        }
        let (c, h2) = gamma_decode_u64(q);
        *n = h2;
        Ok(Node { k: k_total, kind: NodeKind::Nat(BigUint::from(c)) })
    } else if h < d_inner {
        *n = 0;
        Ok(Node { k: k_total, kind: NodeKind::Var(h) })
    } else {
        let diff = h - d_inner;
        let q = diff >> 1;
        if (diff & 1) == 0 {
            *n = q;
            Ok(Node { k: k_total, kind: NodeKind::App { right: 0 } })
        } else {
            *n = 0;
            Ok(Node { k: k_total, kind: NodeKind::Nat(BigUint::from(q)) })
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

/// Decode an arbitrary-precision `EID` into its canonical [`Expr`].
pub fn decode_eid(eid: &BigUint, context: u64) -> Result<Expr, CodecError> {
    let mut cursor = eid.clone();
    let expr = decode_expr_stream(&mut cursor, context, false)?;
    debug_assert!(cursor.is_zero());
    Ok(expr)
}

/// Convenience helper decoding a `u64` `EID` via [`decode_eid_u64_fast`].
pub fn decode_eid_u64(eid: u64, context: u64) -> Result<Expr, CodecError> {
    decode_eid_u64_fast(eid, context)
}

/// Encode a canonical [`Expr`] into its exact `EID`.
pub fn encode_eid(expr: &Expr, context: u64) -> Result<BigUint, CodecError> {
    encode_expr_stream(expr, context, false, BigUint::zero())
}
