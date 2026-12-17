//! Memoized iterative modular arithmetic and generalized Euler totient chains for [`SymNat`].
//!
//! Handles arbitrary shared DAGs (`Add`, `Mul`, `Pow`, `Sub`) and gigantic non-coprime
//! tetration towers (`Tetrate`) with zero recursion in spines, zero `Mutex` (`wasm32`-clean),
//! and zero floating-point arithmetic (`0` floats).

use crate::sym_nat::{SymNat, SymOp, SymTetrate};
use num_bigint::BigUint;
use num_traits::ToPrimitive;
use rustc_hash::FxHashMap;
use std::cell::RefCell;
use std::sync::Arc;

const MAX_PHI_CACHE: usize = 4096;

thread_local! {
    static PHI_CACHE: RefCell<FxHashMap<u64, u64>> = RefCell::new(FxHashMap::default());
}

/// Exact modular reduction `n mod m`, returning `0` for `m <= 1`.
#[must_use]
pub(crate) fn modulo(n: &SymNat, m: u64) -> u64 {
    if m <= 1 { return 0; }
    match n {
        SymNat::Small(v) => v % m,
        SymNat::Big(b) => (b.as_ref() % BigUint::from(m)).to_u64().unwrap_or(0),
        SymNat::Expr(_) | SymNat::Tetrate(_) => ModCtx::default().eval(n, m),
    }
}

#[derive(Default)]
struct ModCtx { memo: FxHashMap<(usize, u64), u64> }

enum ModTask<'a> {
    Eval(&'a SymNat, u64),
    FinishAdd(usize, u64),
    FinishMul(usize, u64),
    FinishSub(usize, u64),
    FinishPow(usize, u64, u64, bool),
}

impl ModCtx {
    fn eval(&mut self, root: &SymNat, m0: u64) -> u64 {
        if m0 <= 1 { return 0; }
        let (mut tasks, mut vals) = (vec![ModTask::Eval(root, m0)], Vec::<u64>::new());
        while let Some(task) = tasks.pop() {
            match task {
                ModTask::Eval(n, m) => {
                    if m <= 1 { vals.push(0); continue; }
                    match n {
                        SymNat::Small(v) => vals.push(v % m),
                        SymNat::Big(b) => vals.push((b.as_ref() % BigUint::from(m)).to_u64().unwrap_or(0)),
                        SymNat::Tetrate(arc) => {
                            let ptr = Arc::as_ptr(arc) as usize;
                            let v = if let Some(&v) = self.memo.get(&(ptr, m)) { v } else {
                                let v = self.tetrate_mod(arc, m);
                                self.memo.insert((ptr, m), v);
                                v
                            };
                            vals.push(v);
                        }
                        SymNat::Expr(arc) => {
                            let ptr = Arc::as_ptr(arc) as usize;
                            if let Some(&v) = self.memo.get(&(ptr, m)) { vals.push(v); continue; }
                            match arc.op {
                                SymOp::Add => tasks.extend([ModTask::FinishAdd(ptr, m), ModTask::Eval(&arc.b, m), ModTask::Eval(&arc.a, m)]),
                                SymOp::Mul => tasks.extend([ModTask::FinishMul(ptr, m), ModTask::Eval(&arc.b, m), ModTask::Eval(&arc.a, m)]),
                                SymOp::Sub => tasks.extend([ModTask::FinishSub(ptr, m), ModTask::Eval(&arc.b, m), ModTask::Eval(&arc.a, m)]),
                                SymOp::Pow if arc.b.is_zero() => { let v = 1 % m; self.memo.insert((ptr, m), v); vals.push(v); }
                                SymOp::Pow => {
                                    let phi = euler_totient_cached(m);
                                    if arc.b.ge_u64(phi) {
                                        tasks.extend([ModTask::FinishPow(ptr, m, phi, true), ModTask::Eval(&arc.b, phi), ModTask::Eval(&arc.a, m)]);
                                    } else {
                                        tasks.extend([ModTask::FinishPow(ptr, m, arc.b.to_u64().unwrap_or(0), false), ModTask::Eval(&arc.a, m)]);
                                    }
                                }
                            }
                        }
                    }
                }
                ModTask::FinishAdd(ptr, m) => {
                    let (b, a) = (vals.pop().unwrap_or(0), vals.pop().unwrap_or(0));
                    let v = ((u128::from(a) + u128::from(b)) % u128::from(m)) as u64;
                    self.memo.insert((ptr, m), v); vals.push(v);
                }
                ModTask::FinishMul(ptr, m) => {
                    let (b, a) = (vals.pop().unwrap_or(0), vals.pop().unwrap_or(0));
                    let v = mul_mod(a, b, m);
                    self.memo.insert((ptr, m), v); vals.push(v);
                }
                ModTask::FinishSub(ptr, m) => {
                    let (b, a) = (vals.pop().unwrap_or(0), vals.pop().unwrap_or(0));
                    let v = if a >= b { a - b } else { m - (b - a) };
                    self.memo.insert((ptr, m), v); vals.push(v);
                }
                ModTask::FinishPow(ptr, m, param, add_phi) => {
                    let v = if add_phi {
                        let (e, b) = (vals.pop().unwrap_or(0), vals.pop().unwrap_or(0));
                        pow_mod_u128(b, u128::from(e) + u128::from(param), m)
                    } else {
                        pow_mod_u128(vals.pop().unwrap_or(0), u128::from(param), m)
                    };
                    self.memo.insert((ptr, m), v); vals.push(v);
                }
            }
        }
        vals.pop().unwrap_or(0)
    }

    /// Exact non-coprime Euler totient chain for `tetrate(base, height, top) mod m0`.
    /// Never reduces `base % m` before descending into the exponent tower.
    fn tetrate_mod(&mut self, t: &SymTetrate, m0: u64) -> u64 {
        let (mut chain, mut cur_m, mut offset) = (Vec::<(u64, u64)>::new(), m0, 0u64);
        let mut val = loop {
            if cur_m <= 1 { break 0; }
            if t.height.to_u64().is_some_and(|h| h <= offset) { break self.eval(&t.top, cur_m); }
            if t.base.is_one() { break 1 % cur_m; }
            if t.base.is_zero() {
                let h_rem = (self.eval(&t.height, 2) + (offset & 1)) & 1;
                break (if t.top.is_zero() { h_rem } else { 1 - h_rem }) % cur_m;
            }
            let phi = euler_totient_cached(cur_m);
            match self.tetrate_exact_or_ge(&t.base, &t.height, offset + 1, &t.top, phi) {
                Ok(exact) => break pow_mod_u128(self.eval(&t.base, cur_m), u128::from(exact), cur_m),
                Err(()) => { chain.push((cur_m, phi)); cur_m = phi; offset += 1; }
            }
        };
        for (m, phi) in chain.into_iter().rev() {
            val = pow_mod_u128(self.eval(&t.base, m), u128::from(val) + u128::from(phi), m);
        }
        val
    }

    /// Returns `Ok(v)` with exact `v < threshold` if `tetrate(base, height - offset, top) < threshold`,
    /// or `Err(())` if `>= threshold`.
    fn tetrate_exact_or_ge(
        &mut self, base: &SymNat, height: &SymNat, offset: u64, top: &SymNat, threshold: u64,
    ) -> Result<u64, ()> {
        if threshold == 0 { return Err(()); }
        let rem = height.to_u64().map_or(6, |h| h.saturating_sub(offset));
        if rem == 0 { return if top.ge_u64(threshold) { Err(()) } else { Ok(top.to_u64().unwrap_or(0)) }; }
        if base.is_one() { return if 1 >= threshold { Err(()) } else { Ok(1) }; }
        if base.is_zero() {
            let h_rem = (self.eval(height, 2) + (offset & 1)) & 1;
            let v = if top.is_zero() { h_rem } else { 1 - h_rem };
            return if v >= threshold { Err(()) } else { Ok(v) };
        }
        if rem >= 6 || top.ge_u64(64) { return Err(()); }
        let mut cur = top.to_u64().unwrap_or(0);
        for step in 0..rem {
            let limit = if step + 1 == rem { threshold } else { 64 };
            if cur == 0 {
                if 1 >= limit { return Err(()); }
                cur = 1;
            } else {
                if base.ge_u64(limit) { return Err(()); }
                cur = pow_lt_u64(base.to_u64().unwrap_or(0), cur, limit)?;
            }
        }
        Ok(cur)
    }
}

fn pow_lt_u64(base: u64, mut exp: u64, limit: u64) -> Result<u64, ()> {
    if limit == 0 { return Err(()); }
    if exp == 0 || base == 1 { return if 1 < limit { Ok(1) } else { Err(()) }; }
    if base == 0 { return Ok(0); }
    let (lim, mut acc, mut cur) = (u128::from(limit), 1u128, u128::from(base));
    while exp > 0 {
        if (exp & 1) == 1 { acc = acc.checked_mul(cur).ok_or(())?; if acc >= lim { return Err(()); } }
        exp >>= 1;
        if exp > 0 { cur = cur.checked_mul(cur).ok_or(())?; if cur >= lim { return Err(()); } }
    }
    Ok(acc as u64)
}

#[inline]
fn mul_mod(a: u64, b: u64, m: u64) -> u64 { ((u128::from(a) * u128::from(b)) % u128::from(m)) as u64 }

fn pow_mod_u128(base: u64, mut exp: u128, m: u64) -> u64 {
    let (mut acc, mut cur) = (1u64 % m, base % m);
    while exp > 0 {
        if (exp & 1) == 1 { acc = mul_mod(acc, cur, m); }
        cur = mul_mod(cur, cur, m);
        exp >>= 1;
    }
    acc
}

fn gcd_u64(mut a: u64, mut b: u64) -> u64 { while b != 0 { let t = a % b; a = b; b = t; } a }

/// Deterministic Miller-Rabin primality test exact for all `u64`.
fn is_prime_u64(n: u64) -> bool {
    if n < 2 { return false; }
    for p in [2u64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] {
        if n == p { return true; }
        if n.is_multiple_of(p) { return false; }
    }
    let s = (n - 1).trailing_zeros();
    let d = (n - 1) >> s;
    for a in [2u64, 325, 9375, 28178, 450775, 9780504, 1795265022] {
        if a % n == 0 { continue; }
        let mut x = pow_mod_u128(a, u128::from(d), n);
        if x == 1 || x == n - 1 { continue; }
        if (1..s).all(|_| { x = mul_mod(x, x, n); x != n - 1 }) { return false; }
    }
    true
}

fn pollard_rho(n: u64) -> u64 {
    if n.is_multiple_of(2) { return 2; }
    let mut c = 1u64;
    loop {
        let (mut x, mut y, mut d) = (2u64, 2u64, 1u64);
        while d == 1 {
            x = ((u128::from(mul_mod(x, x, n)) + u128::from(c)) % u128::from(n)) as u64;
            y = ((u128::from(mul_mod(y, y, n)) + u128::from(c)) % u128::from(n)) as u64;
            y = ((u128::from(mul_mod(y, y, n)) + u128::from(c)) % u128::from(n)) as u64;
            d = gcd_u64(x.abs_diff(y), n);
        }
        if d != n { return d; }
        c += 1;
    }
}

fn euler_totient_cached(n: u64) -> u64 {
    if n <= 1 { return n; }
    if let Some(v) = PHI_CACHE.with(|c| c.borrow().get(&n).copied()) { return v; }
    let v = euler_totient(n);
    PHI_CACHE.with(|c| {
        let mut map = c.borrow_mut();
        if map.len() >= MAX_PHI_CACHE { map.clear(); }
        map.insert(n, v);
    });
    v
}

fn euler_totient(n: u64) -> u64 {
    if n <= 1 { return n; }
    let (mut factors, mut stack) = (Vec::new(), vec![n]);
    while let Some(cur) = stack.pop() {
        if cur <= 1 { continue; }
        if is_prime_u64(cur) { factors.push(cur); }
        else { let d = pollard_rho(cur); stack.extend([d, cur / d]); }
    }
    factors.sort_unstable();
    factors.dedup();
    factors.into_iter().fold(n, |acc, p| (acc / p) * (p - 1))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sym_nat::SymExpr;

    #[test]
    fn tetrate_modulo_non_coprime_and_huge_towers() {
        let big_h = SymNat::from_biguint(BigUint::from(10u32).pow(100));
        let t2 = SymNat::from_u64(2).tetrate(&big_h, &SymNat::one());
        assert_eq!((t2.modulo(1000), t2.modulo(0), t2.modulo(1)), (736, 0, 0));

        let mk_raw = |b: u64, h: u64, top: u64| SymNat::Tetrate(Arc::new(SymTetrate {
            base: SymNat::from_u64(b), height: SymNat::from_u64(h), top: SymNat::from_u64(top), bits_lb: 0,
        }));
        assert_eq!((mk_raw(6, 2, 0).modulo(12), mk_raw(6, 3, 0).modulo(12), mk_raw(6, 2, 1).modulo(12)), (6, 0, 0));
        assert_eq!((mk_raw(12, 1, 0).modulo(12), mk_raw(12, 2, 0).modulo(12), mk_raw(12, 3, 0).modulo(12)), (1, 0, 0));
        assert_eq!((mk_raw(0, 1, 0).modulo(7), mk_raw(0, 2, 0).modulo(7), mk_raw(0, 1, 5).modulo(7), mk_raw(0, 2, 5).modulo(7)), (1, 0, 0, 1));
        assert_eq!((mk_raw(1, 99, 5).modulo(7), mk_raw(5, 0, 9).modulo(7)), (1, 2));
    }

    #[test]
    fn shared_dag_memoization_is_linear() {
        let mut cur = SymNat::from_u64(2).pow(&SymNat::from_u64(20_000));
        let base_mod = cur.modulo(1_000_000_007);
        for _ in 0..100 {
            cur = SymNat::Expr(Arc::new(SymExpr { op: SymOp::Add, a: cur.clone(), b: cur, bits_lb: 20_001 }));
        }
        assert_eq!(cur.modulo(1_000_000_007), mul_mod(base_mod, pow_mod_u128(2, 100, 1_000_000_007), 1_000_000_007));
    }
}
