//! Exact symbolic arbitrary-precision natural numbers (`SymNat`).
//!
//! Eagerly folds into `u64` / `BigUint` up to [`MAX_EAGER_BITS`] bits, and preserves
//! exact symbolic ASTs (`Add`, `Mul`, `Pow`, `Sub`, `Tetrate`) beyond that with zero
//! truncation and zero floating-point arithmetic (`0` floats).

use num_bigint::BigUint;
use num_traits::{One, ToPrimitive, Zero};
use std::fmt;
use std::sync::Arc;

/// Maximum bit-length for eager concrete evaluation before keeping a symbolic [`SymExpr`].
pub const MAX_EAGER_BITS: u64 = 8192;

/// Binary arithmetic operation for symbolic natural numbers.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SymOp { Add, Mul, Pow, Sub }

/// Exact symbolic arithmetic expression with a guaranteed bit-length lower bound.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct SymExpr { pub op: SymOp, pub a: SymNat, pub b: SymNat, pub bits_lb: u64 }

/// Exact symbolic iterated exponentiation (`base ^ (base ^ ... (base ^ top))`, `height` times).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct SymTetrate { pub base: SymNat, pub height: SymNat, pub top: SymNat, pub bits_lb: u64 }

/// Exact natural number: compact `u64`, heap `BigUint`, symbolic expression, or tetration tower.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum SymNat {
    Small(u64),
    Big(Arc<BigUint>),
    Expr(Arc<SymExpr>),
    Tetrate(Arc<SymTetrate>),
}

impl SymNat {
    #[must_use] pub const fn from_u64(v: u64) -> Self { Self::Small(v) }
    #[must_use] pub const fn zero() -> Self { Self::Small(0) }
    #[must_use] pub const fn one() -> Self { Self::Small(1) }

    #[must_use]
    pub fn from_biguint(v: BigUint) -> Self {
        v.to_u64().map_or_else(|| Self::Big(Arc::new(v)), Self::Small)
    }

    /// O(1) structural/pointer equality check (`Arc::ptr_eq` for symbolic trees).
    #[must_use]
    pub fn fast_eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Small(a), Self::Small(b)) => a == b,
            (Self::Big(a), Self::Big(b)) => Arc::ptr_eq(a, b) || a == b,
            (Self::Expr(a), Self::Expr(b)) => Arc::ptr_eq(a, b),
            (Self::Tetrate(a), Self::Tetrate(b)) => Arc::ptr_eq(a, b),
            _ => false,
        }
    }

    #[must_use]
    pub fn is_zero(&self) -> bool {
        match self {
            Self::Small(v) => *v == 0,
            Self::Big(b) => b.is_zero(),
            Self::Expr(e) => e.bits_lb == 0 && self.to_biguint_bounded(1).is_some_and(|v| v.is_zero()),
            Self::Tetrate(t) => t.bits_lb == 0 && self.to_biguint_bounded(1).is_some_and(|v| v.is_zero()),
        }
    }

    #[must_use]
    pub fn is_one(&self) -> bool {
        match self {
            Self::Small(v) => *v == 1,
            Self::Big(b) => b.is_one(),
            Self::Expr(e) => e.bits_lb <= 1 && self.to_biguint_bounded(1).is_some_and(|v| v.is_one()),
            Self::Tetrate(t) => t.bits_lb <= 1 && self.to_biguint_bounded(1).is_some_and(|v| v.is_one()),
        }
    }

    /// Exact bit-length lower bound (`0` for `0`, `>= 1` for positive values).
    #[must_use]
    pub fn bits_lower_bound(&self) -> u64 {
        match self {
            Self::Small(v) => bitlen_u64(*v),
            Self::Big(b) => b.bits(),
            Self::Expr(e) => e.bits_lb,
            Self::Tetrate(t) => t.bits_lb,
        }
    }

    #[must_use]
    fn bits_upper_bound(&self) -> Option<u64> {
        match self {
            Self::Small(v) => Some(bitlen_u64(*v)),
            Self::Big(b) => Some(b.bits()),
            Self::Expr(e) => match e.op {
                SymOp::Sub => e.a.bits_upper_bound(),
                SymOp::Add => e.a.bits_upper_bound()?.max(e.b.bits_upper_bound()?).checked_add(1),
                SymOp::Mul => e.a.bits_upper_bound()?.checked_add(e.b.bits_upper_bound()?),
                SymOp::Pow => e.a.bits_upper_bound()?.checked_mul(e.b.to_u64()?),
            },
            Self::Tetrate(_) => None,
        }
    }

    /// Returns the exact `u64` value if it fits in `u64`.
    #[must_use]
    pub fn to_u64(&self) -> Option<u64> {
        match self {
            Self::Small(v) => Some(*v),
            Self::Big(b) => b.to_u64(),
            Self::Expr(e) => (e.bits_lb <= 64).then(|| self.to_biguint_bounded(64)?.to_u64()).flatten(),
            Self::Tetrate(t) => (t.bits_lb <= 64).then(|| self.to_biguint_bounded(64)?.to_u64()).flatten(),
        }
    }

    /// Materialize as an exact [`BigUint`] iff the value fits within `max_bits` bits.
    #[must_use]
    pub fn to_biguint_bounded(&self, max_bits: u64) -> Option<BigUint> {
        if self.bits_lower_bound() > max_bits { return None; }
        match self {
            Self::Small(v) => (bitlen_u64(*v) <= max_bits).then(|| BigUint::from(*v)),
            Self::Big(b) => (b.bits() <= max_bits).then(|| (**b).clone()),
            Self::Expr(e) => match e.op {
                SymOp::Add => {
                    let s = e.a.to_biguint_bounded(max_bits)? + e.b.to_biguint_bounded(max_bits)?;
                    (s.bits() <= max_bits).then_some(s)
                }
                SymOp::Mul => {
                    let p = e.a.to_biguint_bounded(max_bits)? * e.b.to_biguint_bounded(max_bits)?;
                    (p.bits() <= max_bits).then_some(p)
                }
                SymOp::Pow => pow_bounded(&e.a.to_biguint_bounded(max_bits)?, e.b.to_u64()?, max_bits),
                SymOp::Sub => {
                    let a = e.a.to_biguint_bounded(max_bits.saturating_add(1))?;
                    let b = e.b.to_biguint_bounded(max_bits.saturating_add(1))?;
                    let d = if a >= b { a - b } else { BigUint::zero() };
                    (d.bits() <= max_bits).then_some(d)
                }
            },
            Self::Tetrate(t) => {
                if t.height.is_zero() { return t.top.to_biguint_bounded(max_bits); }
                if t.base.is_one() { return (1 <= max_bits).then(BigUint::one); }
                if t.base.is_zero() {
                    let odd = t.height.modulo(2) == 1;
                    let v = if t.top.is_zero() { u64::from(odd) } else { u64::from(!odd) };
                    return (bitlen_u64(v) <= max_bits).then(|| BigUint::from(v));
                }
                let h = t.height.to_u64()?;
                let mut cur = t.top.to_biguint_bounded(max_bits)?;
                for _ in 0..h {
                    let exp = cur.to_u64()?;
                    if exp == 0 {
                        if max_bits == 0 { return None; }
                        cur = BigUint::one();
                    } else {
                        cur = pow_bounded(&t.base.to_biguint_bounded(max_bits)?, exp, max_bits)?;
                    }
                }
                Some(cur)
            }
        }
    }

    /// Exact addition, folding eagerly up to [`MAX_EAGER_BITS`].
    #[must_use]
    pub fn add(&self, other: &Self) -> Self {
        if self.is_zero() { return other.clone(); }
        if other.is_zero() { return self.clone(); }
        if let (Some(a), Some(b)) = (self.as_concrete(), other.as_concrete()) {
            if a.bits().max(b.bits()) <= MAX_EAGER_BITS {
                let sum = a + b;
                if sum.bits() <= MAX_EAGER_BITS { return Self::from_biguint(sum); }
            }
        }
        let (la, lb) = (self.bits_lower_bound(), other.bits_lower_bound());
        let bits_lb = if la == lb && la > 0 { la.saturating_add(1) } else { la.max(lb) };
        Self::Expr(Arc::new(SymExpr { op: SymOp::Add, a: self.clone(), b: other.clone(), bits_lb }))
    }

    /// Exact multiplication, folding eagerly up to [`MAX_EAGER_BITS`].
    #[must_use]
    pub fn mul(&self, other: &Self) -> Self {
        if self.is_zero() || other.is_zero() { return Self::zero(); }
        if self.is_one() { return other.clone(); }
        if other.is_one() { return self.clone(); }
        if let (Self::Expr(e1), Self::Expr(e2)) = (self, other) {
            if e1.op == SymOp::Pow && e2.op == SymOp::Pow && e1.a.fast_eq(&e2.a) {
                return e1.a.pow(&e1.b.add(&e2.b));
            }
        }
        if let (Some(a), Some(b)) = (self.as_concrete(), other.as_concrete()) {
            if a.bits().saturating_add(b.bits()).saturating_sub(1) <= MAX_EAGER_BITS {
                let prod = a * b;
                if prod.bits() <= MAX_EAGER_BITS { return Self::from_biguint(prod); }
            }
        }
        let bits_lb = self.bits_lower_bound().saturating_add(other.bits_lower_bound()).saturating_sub(1);
        Self::Expr(Arc::new(SymExpr { op: SymOp::Mul, a: self.clone(), b: other.clone(), bits_lb }))
    }

    /// Exact exponentiation `self^exp`, folding eagerly up to [`MAX_EAGER_BITS`].
    #[must_use]
    pub fn pow(&self, exp: &Self) -> Self {
        if exp.is_zero() || self.is_one() { return Self::one(); }
        if self.is_zero() { return Self::zero(); }
        if exp.is_one() { return self.clone(); }
        if let Self::Tetrate(t) = exp {
            if self.fast_eq(&t.base) { return self.tetrate(&t.height.add(&Self::one()), &t.top); }
        }
        if let Self::Expr(inner) = self {
            if inner.op == SymOp::Pow { return inner.a.pow(&inner.b.mul(exp)); }
        }
        if let (Some(a), Some(e)) = (self.as_concrete(), exp.to_u64()) {
            if let Some(p) = pow_bounded(&a, e, MAX_EAGER_BITS) { return Self::from_biguint(p); }
        }
        let la = self.bits_lower_bound();
        let bits_lb = exp.to_u64().map_or(u64::MAX, |e| la.saturating_sub(1).saturating_mul(e).saturating_add(1));
        Self::Expr(Arc::new(SymExpr { op: SymOp::Pow, a: self.clone(), b: exp.clone(), bits_lb }))
    }

    /// Exact iterated exponentiation `self ^ (self ^ ... (self ^ top))` (`height` levels).
    #[must_use]
    pub fn tetrate(&self, height: &Self, top: &Self) -> Self {
        if height.is_zero() { return top.clone(); }
        if height.is_one() { return self.pow(top); }
        if self.is_one() { return Self::one(); }
        if self.is_zero() {
            if top.is_zero() { return Self::from_u64(height.modulo(2)); }
            if top.bits_lower_bound() >= 1 { return Self::from_u64(1 - height.modulo(2)); }
        }
        if let Self::Tetrate(t) = top {
            if self.fast_eq(&t.base) { return self.tetrate(&height.add(&t.height), &t.top); }
        }
        if let (Some(h), Some(base), Some(mut cur)) = (
            height.to_u64().filter(|&h| h <= 6), self.as_concrete(), top.as_concrete(),
        ) {
            let mut ok = true;
            for _ in 0..h {
                let Some(next) = cur.to_u64().and_then(|e| pow_bounded(&base, e, MAX_EAGER_BITS)) else { ok = false; break; };
                cur = next;
            }
            if ok { return Self::from_biguint(cur); }
        }
        let bits_lb = tetrate_bits_lb(self, height, top);
        Self::Tetrate(Arc::new(SymTetrate { base: self.clone(), height: height.clone(), top: top.clone(), bits_lb }))
    }

    /// Exact saturating subtraction `max(self - other, 0)` when the ordering is decidable.
    #[must_use]
    pub fn sat_sub(&self, other: &Self) -> Option<Self> {
        if other.is_zero() { return Some(self.clone()); }
        if self.is_zero() || self.fast_eq(other) { return Some(Self::zero()); }
        if let (Some(a), Some(b)) = (self.as_concrete(), other.as_concrete()) {
            return Some(if a >= b { Self::from_biguint(a - b) } else { Self::zero() });
        }
        if let Self::Expr(e) = self {
            match e.op {
                SymOp::Sub => return e.a.sat_sub(&e.b.add(other)),
                SymOp::Add => {
                    if e.b.fast_eq(other) { return Some(e.a.clone()); }
                    if e.a.fast_eq(other) { return Some(e.b.clone()); }
                    if let (Some(eb), Some(o)) = (e.b.as_concrete(), other.as_concrete()) {
                        return if eb >= o { Some(e.a.add(&Self::from_biguint(eb - o))) } else { e.a.sat_sub(&Self::from_biguint(o - eb)) };
                    }
                    if let (Some(ea), Some(o)) = (e.a.as_concrete(), other.as_concrete()) {
                        return if ea >= o { Some(e.b.add(&Self::from_biguint(ea - o))) } else { e.b.sat_sub(&Self::from_biguint(o - ea)) };
                    }
                }
                _ => {}
            }
        }
        let la = self.bits_lower_bound();
        if let Some(ub) = other.bits_upper_bound() {
            if la > ub {
                let bits_lb = if la.saturating_sub(ub) >= 2 { la.saturating_sub(1) } else { 1 };
                return Some(Self::Expr(Arc::new(SymExpr { op: SymOp::Sub, a: self.clone(), b: other.clone(), bits_lb })));
            }
        }
        if self.bits_upper_bound().is_some_and(|ua| other.bits_lower_bound() > ua) { return Some(Self::zero()); }
        None
    }

    /// Exact saturating predecessor `max(self - 1, 0)` when decidable.
    #[must_use]
    pub fn pred(&self) -> Option<Self> { self.sat_sub(&Self::one()) }

    /// Exact modular reduction `self mod m` via memoized generalized Euler totient chain (`0` for `m <= 1`).
    #[must_use]
    pub fn modulo(&self, m: u64) -> u64 { crate::sym_nat_mod::modulo(self, m) }

    pub(crate) fn as_concrete(&self) -> Option<BigUint> {
        match self { Self::Small(v) => Some(BigUint::from(*v)), Self::Big(b) => Some((**b).clone()), _ => None }
    }

    pub(crate) fn ge_u64(&self, threshold: u64) -> bool {
        if threshold == 0 || self.bits_lower_bound() > bitlen_u64(threshold) { return true; }
        match self {
            Self::Small(v) => *v >= threshold,
            Self::Big(b) => b.to_u64().is_none_or(|v| v >= threshold),
            Self::Expr(_) | Self::Tetrate(_) => self.to_biguint_bounded(64).and_then(|v| v.to_u64()).is_none_or(|v| v >= threshold),
        }
    }
}

impl fmt::Display for SymNat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fn fmt_child(n: &SymNat, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            match n { SymNat::Expr(_) | SymNat::Tetrate(_) => write!(f, "({n})"), _ => write!(f, "{n}") }
        }
        match self {
            Self::Small(v) => write!(f, "{v}"),
            Self::Big(b) => write!(f, "{b}"),
            Self::Expr(e) => {
                fmt_child(&e.a, f)?;
                f.write_str(match e.op { SymOp::Add => " + ", SymOp::Mul => " * ", SymOp::Pow => "^", SymOp::Sub => " - " })?;
                fmt_child(&e.b, f)
            }
            Self::Tetrate(t) => {
                fmt_child(&t.base, f)?; f.write_str("^^")?; fmt_child(&t.height, f)?;
                if !t.top.is_one() { write!(f, "[{}]", t.top)?; }
                Ok(())
            }
        }
    }
}

#[inline]
pub(crate) fn bitlen_u64(v: u64) -> u64 { if v == 0 { 0 } else { 64 - u64::from(v.leading_zeros()) } }

fn tetrate_bits_lb(base: &SymNat, height: &SymNat, top: &SymNat) -> u64 {
    let base_lb = base.bits_lower_bound();
    if base_lb < 2 { return 0; }
    let mut val_lb = top.to_u64().unwrap_or_else(|| {
        let tb = top.bits_lower_bound();
        if tb == 0 { 0 } else if tb >= 65 { u64::MAX } else { 1u64 << (tb - 1) }
    });
    let mut bits_lb = top.bits_lower_bound();
    for _ in 0..height.to_u64().unwrap_or(8).min(8) {
        bits_lb = (base_lb - 1).saturating_mul(val_lb).saturating_add(1);
        val_lb = if bits_lb >= 65 { u64::MAX } else { 1u64 << (bits_lb - 1) };
    }
    bits_lb
}

fn pow_bounded(base: &BigUint, mut exp: u64, max_bits: u64) -> Option<BigUint> {
    if exp == 0 || base.is_one() { return (1 <= max_bits).then(BigUint::one); }
    if base.is_zero() { return Some(BigUint::zero()); }
    if base.bits().saturating_sub(1).saturating_mul(exp).saturating_add(1) > max_bits { return None; }
    let (mut acc, mut cur) = (BigUint::one(), base.clone());
    while exp > 0 {
        if (exp & 1) == 1 {
            if acc.bits().saturating_add(cur.bits()).saturating_sub(1) > max_bits { return None; }
            acc *= &cur;
            if acc.bits() > max_bits { return None; }
        }
        exp >>= 1;
        if exp > 0 {
            if cur.bits().saturating_mul(2).saturating_sub(1) > max_bits { return None; }
            cur = &cur * &cur;
            if cur.bits() > max_bits { return None; }
        }
    }
    Some(acc)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn eager_and_symbolic_arithmetic() {
        let p = SymNat::from_u64(2).pow(&SymNat::from_u64(100));
        assert!(matches!(p, SymNat::Big(_)));
        assert_eq!((p.bits_lower_bound(), p.to_biguint_bounded(101), p.to_biguint_bounded(100)), (101, Some(BigUint::one() << 100usize), None));
        let huge = SymNat::from_u64(2).pow(&SymNat::from_u64(100_000));
        assert!(matches!(huge, SymNat::Expr(_)));
        assert_eq!((huge.bits_lower_bound(), huge.to_u64(), huge.to_biguint_bounded(8192), huge.to_string().as_str()), (100_001, None, None, "2^100000"));
        assert_eq!((huge.modulo(7), huge.modulo(1), huge.modulo(2), huge.modulo(12)), (2, 0, 0, 4));
    }

    #[test]
    fn tower_modulo_via_totient_chain() {
        let inner = SymNat::from_u64(2).pow(&SymNat::from_u64(50_331_648));
        let tower = SymNat::from_u64(2).pow(&inner);
        assert!(matches!(tower, SymNat::Expr(_)));
        assert_eq!((tower.modulo(7), tower.to_string().as_str()), (2, "2^(2^50331648)"));
        let e = SymNat::from_u64(2).pow(&SymNat::from_u64(100_000));
        let expected = BigUint::from(2u32).modpow(&BigUint::from(100_000u32), &BigUint::from(1000u32)).to_u64().unwrap();
        assert_eq!(e.modulo(1000), expected);
        let raw = SymNat::Expr(Arc::new(SymExpr { op: SymOp::Pow, a: SymNat::from_u64(2), b: SymNat::from_u64(1), bits_lb: 2 }));
        assert_eq!((raw.modulo(4), raw.modulo(12)), (2, 2));
    }

    #[test]
    fn identities_pow_mul_tetrate_and_sat_sub() {
        let x = SymNat::from_u64(2).pow(&SymNat::from_u64(20_000));
        assert_eq!((x.add(&SymNat::zero()), SymNat::zero().add(&x)), (x.clone(), x.clone()));
        assert_eq!((x.mul(&SymNat::zero()), x.mul(&SymNat::one())), (SymNat::zero(), x.clone()));
        assert_eq!((x.pow(&SymNat::zero()), x.pow(&SymNat::one())), (SymNat::one(), x.clone()));
        assert_eq!((SymNat::zero().pow(&x), SymNat::one().pow(&x)), (SymNat::zero(), SymNat::one()));
        let cubed = x.pow(&SymNat::from_u64(3));
        assert_eq!((cubed.clone(), cubed.modulo(7)), (SymNat::from_u64(2).pow(&SymNat::from_u64(60_000)), 1));
        assert_eq!(x.mul(&SymNat::from_u64(2).pow(&SymNat::from_u64(30_000))), SymNat::from_u64(2).pow(&SymNat::from_u64(50_000)));
        let t5 = SymNat::from_u64(2).tetrate(&SymNat::from_u64(5), &SymNat::one());
        assert!(matches!(t5, SymNat::Tetrate(_)));
        assert_eq!(SymNat::from_u64(2).pow(&t5), SymNat::from_u64(2).tetrate(&SymNat::from_u64(6), &SymNat::one()));
        assert_eq!((SymNat::zero().pred(), SymNat::from_u64(5).sat_sub(&SymNat::from_u64(10))), (Some(SymNat::zero()), Some(SymNat::zero())));
        let xm1 = x.pred().unwrap();
        let xm2 = xm1.pred().unwrap();
        assert_eq!((xm1.modulo(7), xm2.modulo(7)), ((x.modulo(7) + 6) % 7, (x.modulo(7) + 5) % 7));
        assert_eq!(SymNat::from_u64(1000).sat_sub(&x), Some(SymNat::zero()));
    }
}
