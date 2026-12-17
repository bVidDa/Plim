//! Exact `fid-v1` bijection `N <-> Func(arity, assigns, returns)`.
//!
//! Zero floating-point arithmetic. Mirrors `docs/FORMAT.md` Section 3.

use crate::eid::{decode_expr_stream, encode_expr_stream, CodecError, Expr, Node, NodeKind};
use crate::gamma::{gamma_decode, gamma_decode_u64, gamma_encode_u64};
use num_bigint::BigUint;
use num_traits::{ToPrimitive, Zero};

/// Format identifier for canonical Pimp functions.
pub const FID_FORMAT_ID: &str = "fid-v1";

/// A canonical Pimp function with `arity` inputs, sequential local `assigns`, and `>= 1` `returns`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Func {
    /// Number of input parameters (De Bruijn levels `context .. context + arity - 1`).
    pub arity: u64,
    /// Sequential local bindings (`assigns[i]` decoded at depth `context + arity + i`).
    pub assigns: Vec<Expr>,
    /// Output expressions (`returns.len() >= 1`), each decoded at depth `context + arity + assigns.len()`.
    pub returns: Vec<Expr>,
}

/// Decode an arbitrary-precision `FID` into its canonical [`Func`].
pub fn decode_fid(fid: &BigUint, context: u64) -> Result<Func, CodecError> {
    let (k_big, n1) = gamma_decode(fid);
    let (s_big, n2) = gamma_decode(&n1);
    let (m_minus_1_big, mut cursor) = gamma_decode(&n2);

    let arity = k_big.to_u64().ok_or(CodecError::DepthOverflow)?;
    let s = s_big.to_usize().ok_or(CodecError::DepthOverflow)?;
    let m_minus_1 = m_minus_1_big.to_usize().ok_or(CodecError::DepthOverflow)?;
    let m = m_minus_1.checked_add(1).ok_or(CodecError::DepthOverflow)?;

    let base_depth = context.checked_add(arity).ok_or(CodecError::DepthOverflow)?;
    let mut assigns = Vec::with_capacity(s);
    for i in 0..s {
        let d = base_depth
            .checked_add(i as u64)
            .ok_or(CodecError::DepthOverflow)?;
        assigns.push(decode_expr_stream(&mut cursor, d, true)?);
    }

    let ret_depth = base_depth
        .checked_add(s as u64)
        .ok_or(CodecError::DepthOverflow)?;
    let mut returns = Vec::with_capacity(m);
    for j in 0..m {
        let outer_more = j + 1 < m;
        returns.push(decode_expr_stream(&mut cursor, ret_depth, outer_more)?);
    }
    debug_assert!(cursor.is_zero());

    Ok(Func {
        arity,
        assigns,
        returns,
    })
}

/// Header fields unpacked from a `u64` `FID` in O(1) without decoding body expressions.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FidHeader {
    /// Number of input parameters (`k`).
    pub arity: u64,
    /// Number of local assignments (`s`).
    pub assigns: u64,
    /// Number of return expressions (`m >= 1`).
    pub returns: u64,
    /// Remaining packed body cursor after the 3 Elias-gamma header fields.
    pub body_cursor: u64,
}

/// Peek the `(arity, assigns, returns, body_cursor)` header of a `u64` `FID` in O(1)
/// with zero allocations (never OOMs on `2^r - 1` or `u64::MAX`).
#[must_use]
pub fn peek_fid_u64(fid: u64) -> FidHeader {
    let (arity, n1) = gamma_decode_u64(fid);
    let (assigns, n2) = gamma_decode_u64(n1);
    let (m_minus_1, body_cursor) = gamma_decode_u64(n2);
    FidHeader {
        arity,
        assigns,
        returns: m_minus_1 + 1,
        body_cursor,
    }
}

/// Convenience helper decoding a `u64` `FID`.
pub fn decode_fid_u64(fid: u64, context: u64) -> Result<Func, CodecError> {
    decode_fid(&BigUint::from(fid), context)
}

/// Encode a canonical [`Func`] into its exact `FID`.
pub fn encode_fid(func: &Func, context: u64) -> Result<BigUint, CodecError> {
    if func.returns.is_empty() {
        return Err(CodecError::EmptyReturns);
    }
    let s = func.assigns.len();
    let m = func.returns.len();
    let base_depth = context
        .checked_add(func.arity)
        .ok_or(CodecError::DepthOverflow)?;
    let ret_depth = base_depth
        .checked_add(s as u64)
        .ok_or(CodecError::DepthOverflow)?;

    let mut acc = BigUint::zero();
    for j in (0..m).rev() {
        let outer_more = j + 1 < m;
        acc = encode_expr_stream(&func.returns[j], ret_depth, outer_more, acc)?;
    }
    for i in (0..s).rev() {
        let d = base_depth
            .checked_add(i as u64)
            .ok_or(CodecError::DepthOverflow)?;
        acc = encode_expr_stream(&func.assigns[i], d, true, acc)?;
    }

    let n2 = gamma_encode_u64((m - 1) as u64, &acc);
    let n1 = gamma_encode_u64(s as u64, &n2);
    Ok(gamma_encode_u64(func.arity, &n1))
}

/// Losslessly lower a single-output `Func` (`returns.len() == 1`) into a single closed [`Expr`]:
/// `λx_0 ... λx_{k-1}. ((λa_0. ... (λa_{s-1}. R_0) A_{s-1} ...) A_0)`.
///
/// Returns `None` if `returns.len() != 1`, any expression is empty, or binder/index addition overflows.
#[must_use]
pub fn lower_single_output(func: &Func) -> Option<Expr> {
    if func.returns.len() != 1 || func.returns[0].nodes.is_empty() {
        return None;
    }
    // Build nested sharing redexes from innermost assignment outward:
    // Start with R_0; for each assign A_i (from s-1 down to 0):
    //   body = App(lam(body), A_i)
    // Finally wrap the whole expression with `func.arity` outer lambdas.
    let mut body = func.returns[0].clone();
    for assign in func.assigns.iter().rev() {
        if assign.nodes.is_empty() {
            return None;
        }
        // Prepend 1 lambda to `body` (binding a_i).
        let mut lhs = body.nodes;
        lhs[0].k = lhs[0].k.checked_add(1)?;
        let rhs_offset = 1usize.checked_add(lhs.len())?;
        let cap = rhs_offset.checked_add(assign.nodes.len())?;
        let mut combined = Vec::with_capacity(cap);
        combined.push(Node {
            k: 0,
            kind: NodeKind::App { right: rhs_offset },
        });
        for mut n in lhs {
            if let NodeKind::App { right } = &mut n.kind {
                *right = right.checked_add(1)?;
            }
            combined.push(n);
        }
        for mut n in assign.nodes.iter().cloned() {
            if let NodeKind::App { right } = &mut n.kind {
                *right = right.checked_add(rhs_offset)?;
            }
            combined.push(n);
        }
        body = Expr { nodes: combined };
    }
    if func.arity > 0 {
        body.nodes[0].k = body.nodes[0].k.checked_add(func.arity)?;
    }
    Some(body)
}
