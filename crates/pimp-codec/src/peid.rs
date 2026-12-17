//! Exact `peid-v1` and `pfid-v1` bridged codecs (`PID` table + `eid-v1` / `fid-v1`).
//!
//! Zero floating-point arithmetic. Strictly increasing positive `PID` table
//! `1 <= P_0 < P_1 < ... < P_{p-1}` delta-encoded via Elias-gamma gaps
//! `g_0 = P_0 - 1`, `g_i = P_i - P_{i-1} - 1`.

use crate::eid::{decode_eid, encode_eid, CodecError, Expr};
use crate::fid::{decode_fid, encode_fid, Func};
use crate::gamma::{gamma_decode, gamma_decode_u64, gamma_encode, gamma_encode_u64};
use num_bigint::BigUint;
use num_traits::{ToPrimitive, Zero};

/// Format identifier for bridged Pimp expressions (`PID` table + `eid-v1`).
pub const PEID_FORMAT_ID: &str = "peid-v1";

/// Format identifier for bridged Pimp functions (`PID` table + `fid-v1`).
pub const PFID_FORMAT_ID: &str = "pfid-v1";

/// A canonical Pimp expression parameterized by a strictly increasing positive `PID` table.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct BridgedExpr {
    /// Strictly increasing positive program IDs (`1 <= pids[0] < pids[1] < ...`).
    pub pids: Vec<BigUint>,
    /// Expression decoded/encoded with `context = pids.len() as u64`.
    pub expr: Expr,
}

/// A canonical Pimp function parameterized by a strictly increasing positive `PID` table.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct BridgedFunc {
    /// Strictly increasing positive program IDs (`1 <= pids[0] < pids[1] < ...`).
    pub pids: Vec<BigUint>,
    /// Function decoded/encoded with `context = pids.len() as u64`.
    pub func: Func,
}

fn decode_pid_table(n: &BigUint) -> Result<(Vec<BigUint>, BigUint), CodecError> {
    let (p_big, mut cur) = gamma_decode(n);
    let p_usize = p_big.to_usize().ok_or(CodecError::DepthOverflow)?;
    let _ = u64::try_from(p_usize).map_err(|_| CodecError::DepthOverflow)?;
    let mut pids = Vec::with_capacity(p_usize);
    let mut prev = BigUint::zero();
    for _ in 0..p_usize {
        let (gap, next) = gamma_decode(&cur);
        cur = next;
        let pid = prev + gap + 1u32;
        prev = pid.clone();
        pids.push(pid);
    }
    Ok((pids, cur))
}

/// Header fields unpacked from a `u64` `PEID` or `PFID` in O(1) without decoding the PID table.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct PeidHeader {
    /// Number of entries in the strictly increasing positive PID table (`p`).
    pub num_pids: u64,
    /// Remaining packed cursor after decoding `num_pids`.
    pub rest: u64,
}

/// Peek `(num_pids, rest)` of a `u64` `PEID` (or `PFID`) in O(1) with zero allocations.
#[must_use]
pub fn peek_peid_u64(peid: u64) -> PeidHeader {
    let (num_pids, rest) = gamma_decode_u64(peid);
    PeidHeader { num_pids, rest }
}

/// Peek `(num_pids, eid_cursor)` of a `u64` `PEID` in O(1) without allocating `Vec<BigUint>`.
///
/// For `num_pids >= 65`, every Elias-gamma step shrinks the remaining `u64` cursor by at least 2x,
/// so `eid_cursor` is provably `0` (`Var(0) = P0`) in O(1) even for `peid == u64::MAX`.
#[must_use]
pub fn peek_peid_eid_u64(peid: u64) -> Option<(u64, u64)> {
    let PeidHeader { num_pids, mut rest } = peek_peid_u64(peid);
    if num_pids >= 65 {
        return Some((num_pids, 0));
    }
    for _ in 0..num_pids {
        if rest == 0 {
            break;
        }
        let (_, next) = gamma_decode_u64(rest);
        rest = next;
    }
    Some((num_pids, rest))
}

pub(crate) fn validate_pid_table(pids: &[BigUint]) -> Result<u64, CodecError> {
    let p = u64::try_from(pids.len()).map_err(|_| CodecError::DepthOverflow)?;
    for (i, pid) in pids.iter().enumerate() {
        if pid.is_zero() {
            return Err(CodecError::InvalidPidTable);
        }
        if i > 0 && *pid <= pids[i - 1] {
            return Err(CodecError::InvalidPidTable);
        }
    }
    Ok(p)
}

pub(crate) fn wrap_pid_table(pids: &[BigUint], p: u64, mut acc: BigUint) -> BigUint {
    for i in (0..pids.len()).rev() {
        let gap = if i == 0 {
            &pids[0] - 1u32
        } else {
            &pids[i] - &pids[i - 1] - 1u32
        };
        acc = gamma_encode(&gap, &acc);
    }
    gamma_encode_u64(p, &acc)
}

/// Decode an arbitrary-precision `PEID` into its canonical [`BridgedExpr`].
pub fn decode_peid(n: &BigUint) -> Result<BridgedExpr, CodecError> {
    let (pids, cur) = decode_pid_table(n)?;
    let p = pids.len() as u64;
    let expr = decode_eid(&cur, p)?;
    Ok(BridgedExpr { pids, expr })
}

/// Convenience helper decoding a `u64` `PEID`.
pub fn decode_peid_u64(n: u64) -> Result<BridgedExpr, CodecError> {
    decode_peid(&BigUint::from(n))
}

/// Encode a canonical [`BridgedExpr`] into its exact `PEID`.
pub fn encode_peid(be: &BridgedExpr) -> Result<BigUint, CodecError> {
    let p = validate_pid_table(&be.pids)?;
    let acc = encode_eid(&be.expr, p)?;
    Ok(wrap_pid_table(&be.pids, p, acc))
}

/// Decode an arbitrary-precision `PFID` into its canonical [`BridgedFunc`].
pub fn decode_pfid(n: &BigUint) -> Result<BridgedFunc, CodecError> {
    let (pids, cur) = decode_pid_table(n)?;
    let p = pids.len() as u64;
    let func = decode_fid(&cur, p)?;
    Ok(BridgedFunc { pids, func })
}

/// Convenience helper decoding a `u64` `PFID`.
pub fn decode_pfid_u64(n: u64) -> Result<BridgedFunc, CodecError> {
    decode_pfid(&BigUint::from(n))
}

/// Encode a canonical [`BridgedFunc`] into its exact `PFID`.
pub fn encode_pfid(bf: &BridgedFunc) -> Result<BigUint, CodecError> {
    let p = validate_pid_table(&bf.pids)?;
    let acc = encode_fid(&bf.func, p)?;
    Ok(wrap_pid_table(&bf.pids, p, acc))
}
