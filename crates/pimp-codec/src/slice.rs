//! Fixed-PID affine slice for `peid-v1` and `pfid-v1`.
//!
//! For any fixed strictly increasing positive PID table `P = [P_0, ..., P_{p-1}]`, the bridged
//! encoding is an exact affine progression in the inner `EID` (or `FID`):
//!
//! `PEID(P, E) = offset(P) + (E << shift(P))`
//!
//! where `shift(P) = (2*z(p) + 1) + sum_{i=0}^{p-1} (2*z(g_i) + 1)`, `g_0 = P_0 - 1`,
//! `g_i = P_i - P_{i-1} - 1`, `z(v) = floor(log2(v + 1))`, and `offset(P) < 2^shift(P)`.
//!
//! Zero floating-point arithmetic. `wasm32`-clean.

use crate::eid::{encode_eid, CodecError, Expr};
use crate::peid::{validate_pid_table, wrap_pid_table};
use num_bigint::BigUint;
use num_traits::{One, ToPrimitive, Zero};

#[inline]
fn gamma_bits(val: &BigUint) -> u64 {
    let block = val + 1u32;
    let z = block.bits().saturating_sub(1);
    2 * z + 1
}

#[inline]
fn gamma_bits_u64(val: u64) -> u64 {
    let block = u128::from(val) + 1;
    let z = u64::from(127 - block.leading_zeros());
    2 * z + 1
}

/// Exact affine projection for a fixed strictly increasing positive PID table `P`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct PidSlice {
    pids: Vec<BigUint>,
    /// Base `PEID(P, 0)` (strictly less than `1 << shift`).
    pub offset: BigUint,
    /// Exact binary shift `shift(P)` such that `PEID(P, E) = offset + (E << shift)`.
    pub shift: u64,
}

impl PidSlice {
    /// Validate `pids` as strictly increasing positive integers and precompute `(offset, shift)`.
    pub fn new(pids: Vec<BigUint>) -> Result<Self, CodecError> {
        let p = validate_pid_table(&pids)?;
        let mut shift = gamma_bits_u64(p);
        for i in 0..pids.len() {
            let gap = if i == 0 {
                &pids[0] - 1u32
            } else {
                &pids[i] - &pids[i - 1] - 1u32
            };
            shift = shift
                .checked_add(gamma_bits(&gap))
                .ok_or(CodecError::DepthOverflow)?;
        }
        let offset = wrap_pid_table(&pids, p, BigUint::zero());
        Ok(Self {
            pids,
            offset,
            shift,
        })
    }

    /// Borrow the validated PID table `P`.
    #[inline]
    #[must_use]
    pub fn pids(&self) -> &[BigUint] {
        &self.pids
    }

    /// Binder context depth (`pids.len() as u64`) for expressions in this slice.
    #[inline]
    #[must_use]
    pub fn context(&self) -> u64 {
        self.pids.len() as u64
    }

    /// Base offset `PEID(P, 0)`.
    #[inline]
    #[must_use]
    pub fn offset(&self) -> &BigUint {
        &self.offset
    }

    /// Exact bit shift `shift(P)`.
    #[inline]
    #[must_use]
    pub fn shift(&self) -> u64 {
        self.shift
    }

    /// Exact affine stride `2^shift(P)`.
    #[must_use]
    pub fn stride(&self) -> BigUint {
        BigUint::one() << self.shift
    }

    /// Map an inner `EID` (at `context = self.context()`) to its exact `PEID`.
    #[must_use]
    pub fn peid_of_eid(&self, eid: &BigUint) -> BigUint {
        if eid.is_zero() {
            return self.offset.clone();
        }
        &self.offset + (eid << self.shift)
    }

    /// Zero-allocation `u64` fast path for [`Self::peid_of_eid`], returning `None` on `u64` overflow.
    #[must_use]
    pub fn peid_of_eid_u64(&self, eid: u64) -> Option<u64> {
        let off = self.offset.to_u64()?;
        if eid == 0 {
            return Some(off);
        }
        if self.shift >= 64 {
            return None;
        }
        let shifted = u128::from(eid) << self.shift;
        let total = u128::from(off).checked_add(shifted)?;
        u64::try_from(total).ok()
    }

    /// Invert a `PEID` back to its inner `EID` if and only if `peid` belongs to this PID slice.
    #[must_use]
    pub fn eid_of_peid(&self, peid: &BigUint) -> Option<BigUint> {
        if peid < &self.offset {
            return None;
        }
        let diff = peid - &self.offset;
        if let Some(tz) = diff.trailing_zeros() {
            if tz < self.shift {
                return None;
            }
        }
        Some(diff >> self.shift)
    }

    /// Zero-allocation `u64` fast path for [`Self::eid_of_peid`].
    #[must_use]
    pub fn eid_of_peid_u64(&self, peid: u64) -> Option<u64> {
        let off = self.offset.to_u64()?;
        if peid < off {
            return None;
        }
        let diff = peid - off;
        if diff == 0 {
            return Some(0);
        }
        if self.shift >= 64 || u64::from(diff.trailing_zeros()) < self.shift {
            return None;
        }
        Some(diff >> self.shift)
    }

    /// Encode `expr` at `self.context()` and project it into this PID slice's exact `PEID`.
    pub fn peid_of_expr(&self, expr: &Expr) -> Result<BigUint, CodecError> {
        let eid = encode_eid(expr, self.context())?;
        Ok(self.peid_of_eid(&eid))
    }

    /// Check whether `peid` lies in this fixed-PID slice.
    #[must_use]
    pub fn contains_peid(&self, peid: &BigUint) -> bool {
        self.eid_of_peid(peid).is_some()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::eid::{decode_eid_u64, Node, NodeKind};
    use crate::peid::{decode_peid, encode_peid, BridgedExpr};

    #[test]
    fn slice_exact_roundtrip_and_membership() {
        let tables: Vec<Vec<u64>> = vec![
            vec![],
            vec![1],
            vec![1, 19],
            vec![13, 640, 3065],
        ];
        for raw in tables {
            let pids: Vec<BigUint> = raw.iter().copied().map(BigUint::from).collect();
            let slice = PidSlice::new(pids.clone()).unwrap();
            assert_eq!(slice.pids(), pids.as_slice());
            assert_eq!(slice.context(), pids.len() as u64);
            assert!(slice.offset() < &slice.stride());

            if pids.is_empty() {
                assert_eq!(*slice.offset(), BigUint::zero());
                assert_eq!(slice.shift(), 1);
                assert_eq!(slice.stride(), BigUint::from(2u32));
            } else {
                let var0 = BridgedExpr {
                    pids: pids.clone(),
                    expr: Expr {
                        nodes: vec![Node {
                            k: 0,
                            kind: NodeKind::Var(0),
                        }],
                    },
                };
                assert_eq!(*slice.offset(), encode_peid(&var0).unwrap());
            }

            for eid in 0u64..100 {
                let expr = decode_eid_u64(eid, slice.context()).unwrap();
                let be = BridgedExpr {
                    pids: pids.clone(),
                    expr: expr.clone(),
                };
                let expected = encode_peid(&be).unwrap();
                let got = slice.peid_of_eid(&BigUint::from(eid));
                assert_eq!(got, expected, "table={raw:?} eid={eid}");
                assert_eq!(slice.peid_of_expr(&expr).unwrap(), expected);
                assert_eq!(slice.peid_of_eid_u64(eid), expected.to_u64());
                assert_eq!(slice.eid_of_peid(&got), Some(BigUint::from(eid)));
                if let Some(p64) = got.to_u64() {
                    assert_eq!(slice.eid_of_peid_u64(p64), Some(eid));
                }
                assert_eq!(decode_peid(&got).unwrap(), be);
                // Neighboring PEIDs off by 1 cannot belong to the same slice (shift >= 1).
                let plus1 = &got + 1u32;
                assert_eq!(slice.eid_of_peid(&plus1), None);
                assert!(!slice.contains_peid(&plus1));
            }
        }

        // Invalid PID tables rejected
        for bad in [
            vec![BigUint::zero()],
            vec![BigUint::from(3u32), BigUint::from(3u32)],
            vec![BigUint::from(5u32), BigUint::from(2u32)],
        ] {
            assert_eq!(PidSlice::new(bad), Err(CodecError::InvalidPidTable));
        }
    }
}
