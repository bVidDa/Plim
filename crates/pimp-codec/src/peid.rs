//! Exact `peid-v1` and `pfid-v1` bridged codecs (`PID` table + `eid-v1` / `fid-v1`).
//!
//! Zero floating-point arithmetic. Strictly increasing positive `PID` table
//! `1 <= P_0 < P_1 < ... < P_{p-1}` delta-encoded via Elias-gamma gaps
//! `g_0 = P_0 - 1`, `g_i = P_i - P_{i-1} - 1`.

use crate::eid::{decode_eid, encode_eid, CodecError, Expr};
use crate::fid::{decode_fid, encode_fid, Func};
use crate::gamma::{gamma_decode, gamma_encode, gamma_encode_u64};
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

fn validate_pid_table(pids: &[BigUint]) -> Result<u64, CodecError> {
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

fn wrap_pid_table(pids: &[BigUint], p: u64, mut acc: BigUint) -> BigUint {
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
