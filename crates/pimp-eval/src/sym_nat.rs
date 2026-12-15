//! Exact symbolic arbitrary-precision natural numbers (`SymNat`).
//!
//! Eagerly folds into `u64` / `BigUint` up to [`MAX_EAGER_BITS`] bits, and preserves
//! exact symbolic ASTs (`Add`, `Mul`, `Pow`) beyond that with zero truncation and
//! zero floating-point arithmetic (`0` floats).

use num_bigint::BigUint;
use num_traits::{One, ToPrimitive, Zero};
use std::fmt;
use std::sync::Arc;

/// Maximum bit-length for eager concrete evaluation before keeping a symbolic [`SymExpr`].
pub const MAX_EAGER_BITS: u64 = 8192;

/// Binary arithmetic operation for symbolic natural numbers.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SymOp {
    Add,
    Mul,
    Pow,
}

/// Exact symbolic arithmetic expression with a guaranteed bit-length lower bound.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct SymExpr {
    pub op: SymOp,
    pub a: SymNat,
    pub b: SymNat,
    pub bits_lb: u64,
}

/// Exact natural number: compact `u64`, heap `BigUint`, or symbolic expression tree.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum SymNat {
    Small(u64),
    Big(Arc<BigUint>),
    Expr(Arc<SymExpr>),
}

impl SymNat {
    #[must_use]
    pub const fn from_u64(v: u64) -> Self { Self::Small(v) }

    #[must_use]
    pub fn from_biguint(v: BigUint) -> Self {
        v.to_u64().map_or_else(|| Self::Big(Arc::new(v)), Self::Small)
    }

    #[must_use]
    pub const fn zero() -> Self { Self::Small(0) }

    #[must_use]
    pub const fn one() -> Self { Self::Small(1) }

    #[must_use]
    pub fn is_zero(&self) -> bool {
        match self {
            Self::Small(v) => *v == 0,
            Self::Big(b) => b.is_zero(),
            Self::Expr(e) => e.bits_lb == 0 && self.to_biguint_bounded(1).is_some_and(|v| v.is_zero()),
        }
    }

    #[must_use]
    pub fn is_one(&self) -> bool {
        match self {
            Self::Small(v) => *v == 1,
            Self::Big(b) => b.is_one(),
            Self::Expr(e) => e.bits_lb <= 1 && self.to_biguint_bounded(1).is_some_and(|v| v.is_one()),
        }
    }

    /// Exact bit-length lower bound (`0` for `0`, `>= 1` for positive values).
    #[must_use]
    pub fn bits_lower_bound(&self) -> u64 {
        match self {
            Self::Small(v) => bitlen_u64(*v),
            Self::Big(b) => b.bits(),
            Self::Expr(e) => e.bits_lb,
        }
    }

    /// Returns the exact `u64` value if it fits in `u64`.
    #[must_use]
    pub fn to_u64(&self) -> Option<u64> {
        match self {
            Self::Small(v) => Some(*v),
            Self::Big(b) => b.to_u64(),
            Self::Expr(e) => (e.bits_lb <= 64).then(|| self.to_biguint_bounded(64)?.to_u64()).flatten(),
        }
    }

    /// Materialize as an exact [`BigUint`] iff the value fits within `max_bits` bits.
    #[must_use]
    pub fn to_biguint_bounded(&self, max_bits: u64) -> Option<BigUint> {
        if self.bits_lower_bound() > max_bits {
            return None;
        }
        match self {
            Self::Small(v) => (bitlen_u64(*v) <= max_bits).then(|| BigUint::from(*v)),
            Self::Big(b) => (b.bits() <= max_bits).then(|| (**b).clone()),
            Self::Expr(e) => {
                let a = e.a.to_biguint_bounded(max_bits)?;
                match e.op {
                    SymOp::Add => {
                        let s = a + e.b.to_biguint_bounded(max_bits)?;
                        (s.bits() <= max_bits).then_some(s)
                    }
                    SymOp::Mul => {
                        let p = a * e.b.to_biguint_bounded(max_bits)?;
                        (p.bits() <= max_bits).then_some(p)
                    }
                    SymOp::Pow => pow_bounded(&a, e.b.to_u64()?, max_bits),
                }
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

    /// Exact modular reduction `self mod m` (`m > 0`) via generalized Euler totient chain.
    ///
    /// Computes gigantic symbolic towers like `2^(2^50331648) mod 7` in microseconds.
    #[must_use]
    pub fn modulo(&self, m: u64) -> u64 {
        assert!(m > 0, "SymNat::modulo: modulus must be non-zero");
        if m == 1 {
            return 0;
        }
        match self {
            Self::Small(v) => v % m,
            Self::Big(b) => (b.as_ref() % BigUint::from(m)).to_u64().unwrap_or(0),
            Self::Expr(e) => match e.op {
                SymOp::Add => ((u128::from(e.a.modulo(m)) + u128::from(e.b.modulo(m))) % u128::from(m)) as u64,
                SymOp::Mul => mul_mod(e.a.modulo(m), e.b.modulo(m), m),
                SymOp::Pow => {
                    if e.b.is_zero() {
                        return 1 % m;
                    }
                    let base = e.a.modulo(m);
                    let phi = euler_totient(m);
                    let exp = if e.b.ge_u64(phi) {
                        u128::from(e.b.modulo(phi)) + u128::from(phi)
                    } else {
                        u128::from(e.b.to_u64().unwrap_or(0))
                    };
                    pow_mod_u128(base, exp, m)
                }
            },
        }
    }

    fn as_concrete(&self) -> Option<BigUint> {
        match self {
            Self::Small(v) => Some(BigUint::from(*v)),
            Self::Big(b) => Some((**b).clone()),
            Self::Expr(_) => None,
        }
    }

    fn ge_u64(&self, threshold: u64) -> bool {
        if threshold == 0 || self.bits_lower_bound() > bitlen_u64(threshold) {
            return true;
        }
        match self {
            Self::Small(v) => *v >= threshold,
            Self::Big(b) => b.to_u64().is_none_or(|v| v >= threshold),
            Self::Expr(_) => self
                .to_biguint_bounded(64)
                .and_then(|v| v.to_u64())
                .is_none_or(|v| v >= threshold),
        }
    }
}

impl fmt::Display for SymNat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fn fmt_child(n: &SymNat, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            match n {
                SymNat::Expr(_) => write!(f, "({n})"),
                _ => write!(f, "{n}"),
            }
        }
        match self {
            Self::Small(v) => write!(f, "{v}"),
            Self::Big(b) => write!(f, "{b}"),
            Self::Expr(e) => {
                fmt_child(&e.a, f)?;
                match e.op {
                    SymOp::Add => f.write_str(" + ")?,
                    SymOp::Mul => f.write_str(" * ")?,
                    SymOp::Pow => f.write_str("^")?,
                }
                fmt_child(&e.b, f)
            }
        }
    }
}

#[inline]
fn bitlen_u64(v: u64) -> u64 {
    if v == 0 { 0 } else { 64 - u64::from(v.leading_zeros()) }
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

#[inline]
fn mul_mod(a: u64, b: u64, m: u64) -> u64 {
    ((u128::from(a) * u128::from(b)) % u128::from(m)) as u64
}

fn pow_mod_u128(base: u64, mut exp: u128, m: u64) -> u64 {
    let (mut acc, mut cur) = (1u64 % m, base % m);
    while exp > 0 {
        if (exp & 1) == 1 {
            acc = mul_mod(acc, cur, m);
        }
        cur = mul_mod(cur, cur, m);
        exp >>= 1;
    }
    acc
}

fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

/// Deterministic Miller-Rabin primality test exact for all `u64`.
fn is_prime_u64(n: u64) -> bool {
    if n < 2 {
        return false;
    }
    for p in [2u64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] {
        if n == p {
            return true;
        }
        if n.is_multiple_of(p) {
            return false;
        }
    }
    let s = (n - 1).trailing_zeros();
    let d = (n - 1) >> s;
    for a in [2u64, 325, 9375, 28178, 450775, 9780504, 1795265022] {
        if a % n == 0 {
            continue;
        }
        let mut x = pow_mod_u128(a, u128::from(d), n);
        if x == 1 || x == n - 1 {
            continue;
        }
        if (1..s).all(|_| {
            x = mul_mod(x, x, n);
            x != n - 1
        }) {
            return false;
        }
    }
    true
}

fn pollard_rho(n: u64) -> u64 {
    if n.is_multiple_of(2) {
        return 2;
    }
    let mut c = 1u64;
    loop {
        let (mut x, mut y, mut d) = (2u64, 2u64, 1u64);
        while d == 1 {
            x = ((u128::from(mul_mod(x, x, n)) + u128::from(c)) % u128::from(n)) as u64;
            y = ((u128::from(mul_mod(y, y, n)) + u128::from(c)) % u128::from(n)) as u64;
            y = ((u128::from(mul_mod(y, y, n)) + u128::from(c)) % u128::from(n)) as u64;
            d = gcd_u64(x.abs_diff(y), n);
        }
        if d != n {
            return d;
        }
        c += 1;
    }
}

/// Exact Euler totient `phi(n)` for all `n >= 1`.
fn euler_totient(n: u64) -> u64 {
    if n <= 1 {
        return n;
    }
    let mut factors = Vec::new();
    let mut stack = vec![n];
    while let Some(cur) = stack.pop() {
        if cur <= 1 {
            continue;
        }
        if is_prime_u64(cur) {
            factors.push(cur);
        } else {
            let d = pollard_rho(cur);
            stack.push(d);
            stack.push(cur / d);
        }
    }
    factors.sort_unstable();
    factors.dedup();
    factors.into_iter().fold(n, |acc, p| (acc / p) * (p - 1))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn eager_and_symbolic_arithmetic() {
        let p = SymNat::from_u64(2).pow(&SymNat::from_u64(100));
        assert!(matches!(p, SymNat::Big(_)));
        assert_eq!(p.bits_lower_bound(), 101);
        assert_eq!(p.to_biguint_bounded(101), Some(BigUint::one() << 100usize));
        assert_eq!(p.to_biguint_bounded(100), None);

        let huge = SymNat::from_u64(2).pow(&SymNat::from_u64(100_000));
        assert!(matches!(huge, SymNat::Expr(_)));
        assert_eq!(huge.bits_lower_bound(), 100_001);
        assert_eq!(huge.to_u64(), None);
        assert_eq!(huge.to_biguint_bounded(8192), None);
        assert_eq!(huge.to_string(), "2^100000");
        assert_eq!(huge.modulo(7), 2);
        assert_eq!(huge.modulo(1), 0);
        assert_eq!(huge.modulo(2), 0);
        assert_eq!(huge.modulo(12), 4);
    }

    #[test]
    fn tower_modulo_via_totient_chain() {
        let inner = SymNat::from_u64(2).pow(&SymNat::from_u64(50_331_648));
        let tower = SymNat::from_u64(2).pow(&inner);
        assert!(matches!(tower, SymNat::Expr(_)));
        assert_eq!(tower.modulo(7), 2);
        assert_eq!(tower.to_string(), "2^(2^50331648)");

        let e = SymNat::from_u64(2).pow(&SymNat::from_u64(100_000));
        let expected = BigUint::from(2u32)
            .modpow(&BigUint::from(100_000u32), &BigUint::from(1000u32))
            .to_u64()
            .unwrap();
        assert_eq!(e.modulo(1000), expected);

        let raw = SymNat::Expr(Arc::new(SymExpr {
            op: SymOp::Pow,
            a: SymNat::from_u64(2),
            b: SymNat::from_u64(1),
            bits_lb: 2,
        }));
        assert_eq!(raw.modulo(4), 2);
        assert_eq!(raw.modulo(12), 2);
    }

    #[test]
    fn identities_and_nested_pow_collapse() {
        let x = SymNat::from_u64(2).pow(&SymNat::from_u64(20_000));
        assert_eq!(x.add(&SymNat::zero()), x);
        assert_eq!(SymNat::zero().add(&x), x);
        assert_eq!(x.mul(&SymNat::zero()), SymNat::zero());
        assert_eq!(x.mul(&SymNat::one()), x);
        assert_eq!(x.pow(&SymNat::zero()), SymNat::one());
        assert_eq!(x.pow(&SymNat::one()), x);
        assert_eq!(SymNat::zero().pow(&x), SymNat::zero());
        assert_eq!(SymNat::one().pow(&x), SymNat::one());

        let cubed = x.pow(&SymNat::from_u64(3));
        assert_eq!(cubed, SymNat::from_u64(2).pow(&SymNat::from_u64(60_000)));
        assert_eq!(cubed.modulo(7), 1);
    }
}
