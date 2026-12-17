//! Prefix-free Elias-gamma bijection `N <-> N x N`.
//!
//! Zero floating-point arithmetic. Mirrors `docs/FORMAT.md` Section 1.

use num_bigint::BigUint;
use num_traits::{One, Zero};

/// Decode `n >= 0` into `(val, rem)` via Elias-gamma.
///
/// Exact inverse of [`gamma_encode`].
#[must_use]
pub fn gamma_decode(n: &BigUint) -> (BigUint, BigUint) {
    let p = n + 1u32;
    let z = p.trailing_zeros().unwrap_or(0);
    let shifted = &p >> (z + 1);
    let mask = (BigUint::one() << z) - 1u32;
    let t = &shifted & &mask;
    let val = mask + t;
    let rem = shifted >> z;
    (val, rem)
}

/// Encode `(val, rem)` into `n >= 0` via Elias-gamma.
///
/// Exact inverse of [`gamma_decode`].
#[must_use]
pub fn gamma_encode(val: &BigUint, rem: &BigUint) -> BigUint {
    let block = val + 1u32;
    let z = block.bits().saturating_sub(1);
    let pow_z = BigUint::one() << z;
    let t = &block - &pow_z;
    let p = pow_z | (t << (z + 1)) | (rem << (2 * z + 1));
    p - 1u32
}

/// Convenience wrapper for encoding a `u64` value with an arbitrary remainder.
#[must_use]
pub fn gamma_encode_u64(val: u64, rem: &BigUint) -> BigUint {
    if val == 0 {
        return rem << 1;
    }
    let block = u128::from(val) + 1;
    let z = 127 - block.leading_zeros();
    let pow_z = 1u128 << z;
    let t = block - pow_z;
    let low = pow_z | (t << (z + 1));
    let p = BigUint::from(low) | (rem << (2 * z + 1));
    p - 1u32
}

/// Pure `u64`/`u128` Elias-gamma encoder returning `None` if the encoded value exceeds `u64::MAX`.
///
/// Exact inverse of [`gamma_decode_u64`] whenever the result fits in `u64`.
#[must_use]
pub fn gamma_encode_u64_only(val: u64, rem: u64) -> Option<u64> {
    if val == 0 {
        return rem.checked_mul(2);
    }
    let block = u128::from(val) + 1;
    let z = 127 - block.leading_zeros();
    let pow_z = 1u128 << z;
    let t = block - pow_z;
    let low = pow_z | (t << (z + 1));
    let shift = 2 * z + 1;
    let p = if rem == 0 {
        low
    } else {
        if shift >= 128 {
            return None;
        }
        let hi = u128::from(rem) << shift;
        if (hi >> shift) != u128::from(rem) {
            return None;
        }
        low | hi
    };
    u64::try_from(p - 1).ok()
}

/// Fast `u64` decode returning `(val, rem)` when `n` fits in `u64`.
#[must_use]
pub fn gamma_decode_u64(n: u64) -> (u64, u64) {
    let p = u128::from(n) + 1;
    let z = p.trailing_zeros();
    let shifted = p >> (z + 1);
    let mask = (1u128 << z) - 1;
    let t = shifted & mask;
    let val = (mask + t) as u64;
    let rem = (shifted >> z) as u64;
    (val, rem)
}

/// Check if a `BigUint` is zero (helper for concise callers).
#[inline]
#[must_use]
pub fn is_zero(n: &BigUint) -> bool {
    n.is_zero()
}
