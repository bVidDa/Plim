//! Zero-allocation preorder `limb_codec::Node` cursor and pure-β structural matchers
//! (strict Church numerals, projections, `wrap_bridged`, and `pid_compile` helpers).
//! Zero floats (`0` floats). `wasm32`-clean.

use limb_codec::prelude::is_valid_closed;
use limb_codec::Node as LimbNode;
use num_bigint::BigUint;
use num_traits::ToPrimitive;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct TermRef {
    pub idx: usize,
    pub skip: u64,
}

impl TermRef {
    #[inline] pub const fn root() -> Self { Self { idx: 0, skip: 0 } }
    #[inline] pub const fn at(idx: usize) -> Self { Self { idx, skip: 0 } }
    #[inline] pub fn rem_k(self, ns: &[LimbNode]) -> Option<u64> { ns.get(self.idx)?.k.checked_sub(self.skip) }
    #[inline] pub fn peel_lam(self, ns: &[LimbNode]) -> Option<Self> { self.peel_lams(ns, 1) }
    #[inline] pub fn peel_lams(self, ns: &[LimbNode], count: u64) -> Option<Self> {
        let rem = self.rem_k(ns)?;
        (rem >= count).then(|| Self { idx: self.idx, skip: self.skip + count })
    }
    #[inline] pub fn as_app(self, ns: &[LimbNode]) -> Option<(Self, Self)> {
        if self.rem_k(ns)? != 0 { return None; }
        let n = ns[self.idx];
        (n.is_app() && n.right > self.idx + 1 && n.right < ns.len()).then_some((Self::at(self.idx + 1), Self::at(n.right)))
    }
    #[inline] pub fn as_var(self, ns: &[LimbNode]) -> Option<u64> {
        if self.rem_k(ns)? != 0 { return None; }
        let n = ns[self.idx];
        (!n.is_app()).then_some(n.v)
    }
    #[inline] pub fn peel_let(self, ns: &[LimbNode]) -> Option<(Self, Self)> {
        let (lhs, rhs) = self.as_app(ns)?;
        Some((lhs.peel_lam(ns)?, rhs))
    }
    pub fn unroll_apps(mut self, ns: &[LimbNode]) -> (Self, Vec<Self>) {
        let mut args = Vec::new();
        while let Some((lhs, rhs)) = self.as_app(ns) { args.push(rhs); self = lhs; }
        args.reverse();
        (self, args)
    }
    pub fn nth_left_app(mut self, ns: &[LimbNode], steps: usize) -> Option<Self> {
        for _ in 0..steps { self = self.as_app(ns)?.0; }
        Some(self)
    }
    pub fn subtree_end(self, ns: &[LimbNode]) -> Option<usize> {
        let (mut idx, mut need) = (self.idx, 1usize);
        while need > 0 {
            let n = *ns.get(idx)?;
            idx += 1;
            if n.is_app() { need += 1; } else { need -= 1; }
        }
        Some(idx)
    }
    pub fn extract_closed_at(self, ns: &[LimbNode], depth: u64) -> Option<Vec<LimbNode>> {
        let (end, rem_k, base) = (self.subtree_end(ns)?, self.rem_k(ns)?, self.idx);
        let mut out = Vec::with_capacity(end - base);
        for (i, &n) in ns[base..end].iter().enumerate() {
            let k = if i == 0 { rem_k } else { n.k };
            if n.is_app() { out.push(LimbNode::app(k, n.right.checked_sub(base)?)); }
            else { out.push(LimbNode::var(k, n.v.checked_sub(depth)?)); }
        }
        is_valid_closed(&out).then_some(out)
    }
}

/// Strict pure-β Church numeral decoder (`λf x. f^n x`); strictly rejects η-contracted `I`.
pub(crate) fn decode_church_at(ns: &[LimbNode], r: TermRef, depth: u64) -> Option<BigUint> {
    if r.rem_k(ns)? != 2 { return None; }
    let (f_lvl, x_lvl) = (depth, depth.checked_add(1)?);
    let (mut cur, mut count) = (r.peel_lams(ns, 2)?, 0u64);
    loop {
        if let Some((lhs, rhs)) = cur.as_app(ns) {
            if lhs.as_var(ns) != Some(f_lvl) { return None; }
            count = count.checked_add(1)?;
            cur = rhs;
        } else {
            return (cur.as_var(ns) == Some(x_lvl)).then(|| BigUint::from(count));
        }
    }
}

/// Match a projection continuation `λx_0..x_{width-1}. x_j` at binder depth `depth`.
pub(crate) fn match_projection_at(ns: &[LimbNode], r: TermRef, width: usize, depth: u64) -> Option<usize> {
    let w = u64::try_from(width).ok()?;
    if w == 0 || r.rem_k(ns)? != w { return None; }
    let idx = r.peel_lams(ns, w)?.as_var(ns)?.checked_sub(depth)?;
    (idx < w).then_some(idx as usize)
}

/// Unwrap top-level `wrap_bridged`: `((λP_0..P_{p-1}. body) L_0) ... L_{p-1}`.
pub(crate) fn unwrap_bridged(ns: &[LimbNode]) -> Option<(TermRef, Vec<TermRef>)> {
    let (head, args) = TermRef::root().unroll_apps(ns);
    let p = u64::try_from(args.len()).ok()?;
    if p == 0 { return None; }
    Some((head.peel_lams(ns, p)?, args))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[repr(usize)]
pub(crate) enum Helper { Succ = 0, Add = 1, IsPos = 2, And = 3, Pred = 4, Sub = 5 }

pub(crate) fn match_zero(ns: &[LimbNode], r: TermRef, d: u64) -> bool {
    r.rem_k(ns) == Some(2) && r.peel_lams(ns, 2).and_then(|b| b.as_var(ns)) == d.checked_add(1)
}
pub(crate) fn match_app2(ns: &[LimbNode], r: TermRef) -> Option<(TermRef, TermRef, TermRef)> {
    let (fa, b) = r.as_app(ns)?;
    let (f, a) = fa.as_app(ns)?;
    Some((f, a, b))
}
fn match_lam_var(ns: &[LimbNode], r: TermRef, k: u64, v: u64) -> bool {
    r.rem_k(ns) == Some(k) && r.peel_lams(ns, k).and_then(|t| t.as_var(ns)) == Some(v)
}

pub(crate) fn match_helper(ns: &[LimbNode], r: TermRef, d: u64, lvls: &[Option<u64>; 6]) -> Option<Helper> {
    match r.rem_k(ns)? {
        3 => {
            let b = r.peel_lams(ns, 3)?;
            if let Some((f, inner)) = b.as_app(ns) {
                if f.as_var(ns) == Some(d + 1) {
                    if let Some((n, f2, x)) = match_app2(ns, inner) {
                        if (n.as_var(ns), f2.as_var(ns), x.as_var(ns)) == (Some(d), Some(d + 1), Some(d + 2)) {
                            return Some(Helper::Succ);
                        }
                    }
                }
            }
            let (fab, a3) = b.as_app(ns)?;
            let (n, a1, a2) = match_app2(ns, fab)?;
            let ok1 = a1.rem_k(ns) == Some(2) && a1.peel_lams(ns, 2).and_then(|t| t.as_app(ns)).is_some_and(|(h, gf)| {
                h.as_var(ns) == Some(d + 4) && gf.as_app(ns).is_some_and(|(g, f)| g.as_var(ns) == Some(d + 3) && f.as_var(ns) == Some(d + 1))
            });
            (n.as_var(ns) == Some(d) && ok1 && match_lam_var(ns, a2, 1, d + 2) && match_lam_var(ns, a3, 1, d + 3))
                .then_some(Helper::Pred)
        }
        4 => {
            let (mf, nfx) = r.peel_lams(ns, 4)?.as_app(ns)?;
            let (m, f1) = mf.as_app(ns)?;
            let (n, f2, x) = match_app2(ns, nfx)?;
            ((m.as_var(ns), f1.as_var(ns), n.as_var(ns), f2.as_var(ns), x.as_var(ns))
                == (Some(d), Some(d + 2), Some(d + 1), Some(d + 2), Some(d + 3)))
                .then_some(Helper::Add)
        }
        1 => {
            let (n, a1, a2) = match_app2(ns, r.peel_lam(ns)?)?;
            (n.as_var(ns) == Some(d) && match_lam_var(ns, a1, 3, d + 2) && match_lam_var(ns, a2, 2, d + 2))
                .then_some(Helper::IsPos)
        }
        2 => {
            let (f, a, c) = match_app2(ns, r.peel_lams(ns, 2)?)?;
            if f.as_var(ns) == Some(d) && a.as_var(ns) == Some(d + 1) && match_lam_var(ns, c, 2, d + 3) {
                return Some(Helper::And);
            }
            let pred_lvl = lvls[Helper::Pred as usize]?;
            ((f.as_var(ns), a.as_var(ns), c.as_var(ns)) == (Some(d + 1), Some(pred_lvl), Some(d)))
                .then_some(Helper::Sub)
        }
        _ => None,
    }
}

fn church_node_count(n: &BigUint) -> Option<u64> { n.to_u64()?.checked_mul(2)?.checked_add(1) }

fn push_church_shifted(n: &BigUint, lvl: u64, base: usize, out: &mut Vec<LimbNode>) -> Option<()> {
    let (count, x_lvl) = (n.to_usize()?, lvl.checked_add(1)?);
    if count == 0 { out.push(LimbNode::var(2, x_lvl)); return Some(()); }
    for i in 0..count {
        out.push(LimbNode::app(if i == 0 { 2 } else { 0 }, base.checked_add(2 * i + 2)?));
        out.push(LimbNode::var(0, lvl));
    }
    out.push(LimbNode::var(0, x_lvl));
    Some(())
}

pub(crate) fn encode_church_bounded(n: &BigUint, max_nodes: u64) -> Option<Vec<LimbNode>> {
    let need = church_node_count(n)?;
    if need > max_nodes { return None; }
    let mut out = Vec::with_capacity(usize::try_from(need).ok()?);
    push_church_shifted(n, 0, 0, &mut out)?;
    Some(out)
}

pub(crate) fn build_cps_tuple(outputs: &[BigUint], max_nodes: u64) -> Option<Vec<LimbNode>> {
    let w = outputs.len();
    let mut need = u64::try_from(w).ok()?.checked_add(1)?;
    for y in outputs { need = need.checked_add(church_node_count(y)?)?; if need > max_nodes { return None; } }
    let mut out = Vec::with_capacity(usize::try_from(need).ok()?);
    for i in 0..w { out.push(LimbNode::app(u64::from(i == 0), 0)); }
    out.push(LimbNode::var(0, 0));
    for (j, y) in outputs.iter().enumerate() {
        let off = out.len();
        out[w - 1 - j].right = off;
        push_church_shifted(y, 1, off, &mut out)?;
    }
    debug_assert!(is_valid_closed(&out));
    Some(out)
}

pub(crate) fn build_applied_continuation(k_closed: &[LimbNode], outputs: &[BigUint], max_nodes: u64) -> Option<Vec<LimbNode>> {
    let w = outputs.len();
    let mut need = u64::try_from(w).ok()?.checked_add(u64::try_from(k_closed.len()).ok()?)?;
    for y in outputs { need = need.checked_add(church_node_count(y)?)?; if need > max_nodes { return None; } }
    let mut out = Vec::with_capacity(usize::try_from(need).ok()?);
    out.resize(w, LimbNode::app(0, 0));
    for &n in k_closed {
        out.push(if n.is_app() { LimbNode::app(n.k, n.right.checked_add(w)?) } else { n });
    }
    for (j, y) in outputs.iter().enumerate() {
        let off = out.len();
        out[w - 1 - j].right = off;
        push_church_shifted(y, 0, off, &mut out)?;
    }
    debug_assert!(is_valid_closed(&out));
    Some(out)
}
