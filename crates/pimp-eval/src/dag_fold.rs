//! Structural recognizers, pure-beta Church/Repeat folds, and `Expr` conversion for [`DagEngine`].
//!
//! Pure-beta ZERO eta, zero Rust recursion, zero floating-point arithmetic (`0` floats).

use crate::dag::{DagEngine, DagId, DagNode, DagStatus};
use crate::sym_nat::{SymNat, MAX_EAGER_BITS};
use pimp_codec::{Expr, Node, NodeKind};
use rustc_hash::FxHashSet;

impl DagEngine {
    pub(crate) fn uses_index(&self, root: DagId, target: u32) -> bool {
        if self.meta[root as usize].free <= target { return false; }
        let (mut stack, mut seen) = (vec![(root, target)], FxHashSet::default());
        while let Some((id, d)) = stack.pop() {
            if self.meta[id as usize].free <= d || !seen.insert((id, d)) { continue; }
            match self.nodes[id as usize] {
                DagNode::Var(v) if v == d => return true,
                DagNode::Lam(b) => match d.checked_add(1) { Some(d1) => stack.push((b, d1)), None => return true },
                DagNode::DropLam(_, b) | DagNode::Repeat(_, b) => stack.push((b, d)),
                DagNode::App(l, r) => stack.extend([(r, d), (l, d)]),
                _ => {}
            }
        }
        false
    }

    #[inline]
    pub(crate) fn is_active_repeat_head(&self, g: DagId) -> bool {
        matches!(self.nodes[g as usize], DagNode::Lam(_) | DagNode::DropLam(_, _) | DagNode::Nat(_) | DagNode::AddK(_) | DagNode::Repeat(_, _))
    }

    pub(crate) fn is_app_normal(&self, l: DagId, r: DagId) -> bool {
        match &self.nodes[l as usize] {
            DagNode::Lam(_) | DagNode::DropLam(_, _) | DagNode::Nat(_) => return false,
            DagNode::AddK(_) if matches!(self.nodes[r as usize], DagNode::Acc(_)) => return false,
            DagNode::Repeat(k, g) if k.is_zero() || k.is_one() || self.is_active_repeat_head(*g) => return false,
            _ => {}
        }
        if let DagNode::App(rf, _) = self.nodes[r as usize] {
            if let DagNode::Repeat(_, g) = &self.nodes[rf as usize] {
                if l == *g || matches!(&self.nodes[l as usize], DagNode::Repeat(_, g2) if g2 == g) { return false; }
            }
        }
        true
    }

    pub(crate) fn extract_sym_nat(&self, id: DagId) -> Option<SymNat> {
        match &self.nodes[id as usize] {
            DagNode::Nat(n) | DagNode::Acc(n) => Some(n.clone()),
            DagNode::Lam(b) => match &self.nodes[*b as usize] {
                DagNode::Repeat(n, g) if matches!(self.nodes[*g as usize], DagNode::Var(0)) => Some(n.clone()),
                DagNode::Lam(b2) => match self.nodes[*b2 as usize] {
                    DagNode::App(r, x) if matches!(self.nodes[x as usize], DagNode::Var(0)) => match &self.nodes[r as usize] {
                        DagNode::Repeat(n, g) if matches!(self.nodes[*g as usize], DagNode::Var(1)) => Some(n.clone()),
                        _ => None,
                    },
                    _ => None,
                },
                _ => None,
            },
            _ => None,
        }
    }

    /// Extended Church numeral extraction (also reads `I` and small/additive `λf x. f^n x`).
    pub(crate) fn extract_church_sym_nat(&self, id: DagId) -> Option<SymNat> {
        if let Some(n) = self.extract_sym_nat(id) { return Some(n); }
        let DagNode::Lam(b1) = self.nodes[id as usize] else { return None; };
        if matches!(self.nodes[b1 as usize], DagNode::Var(0)) { return Some(SymNat::one()); }
        let DagNode::Lam(mut cur) = self.nodes[b1 as usize] else { return None; };
        let mut total = SymNat::zero();
        for _ in 0..=256 {
            match self.nodes[cur as usize] {
                DagNode::Var(0) => return Some(total),
                DagNode::App(f, rest) => {
                    match &self.nodes[f as usize] {
                        DagNode::Var(1) => total = total.add(&SymNat::one()),
                        DagNode::Repeat(n, g) if matches!(self.nodes[*g as usize], DagNode::Var(1)) => total = total.add(n),
                        _ => return None,
                    }
                    cur = rest;
                }
                _ => return None,
            }
        }
        None
    }

    pub(crate) fn church_nat_dag(&mut self, n: &SymNat) -> Result<DagId, DagStatus> {
        let (v0, v1) = (self.intern_req(DagNode::Var(0))?, self.intern_req(DagNode::Var(1))?);
        let body = if let Some(nv) = n.to_u64().filter(|&v| v <= self.max_nat_expand) {
            let mut cur = v0;
            for _ in 0..nv { cur = self.intern_req(DagNode::App(v1, cur))?; }
            cur
        } else {
            let rep = self.intern_req(DagNode::Repeat(n.clone(), v1))?;
            self.intern_req(DagNode::App(rep, v0))?
        };
        let lam1 = self.intern_req(DagNode::Lam(body))?;
        self.intern_req(DagNode::Lam(lam1))
    }

    pub(crate) fn apply_repeat_n(&mut self, k: &SymNat, f: DagId, x: DagId) -> Result<DagId, DagStatus> {
        if k.is_zero() { return Ok(x); }
        if let Some(kv) = k.to_u64().filter(|&v| v <= self.max_nat_expand) {
            let mut cur = x;
            for _ in 0..kv { cur = self.intern_req(DagNode::App(f, cur))?; }
            Ok(cur)
        } else {
            let rep = self.intern_req(DagNode::Repeat(k.clone(), f))?;
            self.intern_req(DagNode::App(rep, x))
        }
    }

    pub(crate) fn fuse_app(&mut self, l: DagId, r: DagId) -> Result<(DagId, u64), DagStatus> {
        if let (DagNode::AddK(k), DagNode::Acc(v)) = (&self.nodes[l as usize], &self.nodes[r as usize]) {
            let sum = v.add(k);
            return Ok((self.intern_req(DagNode::Acc(sum))?, 1));
        }
        if let DagNode::Repeat(k, g) = &self.nodes[l as usize] {
            let (k, g) = (k.clone(), *g);
            if self.is_whole_pred(g) {
                if let Some(diff) = self.extract_church_sym_nat(r).and_then(|n| n.sat_sub(&k)) {
                    return Ok((self.church_nat_dag(&diff)?, 1));
                }
            }
        }
        if let DagNode::App(rf, rx) = self.nodes[r as usize] {
            if let DagNode::Repeat(k, g) = &self.nodes[rf as usize] {
                let (k, g) = (k.clone(), *g);
                let fused_k = if l == g { Some(k.add(&SymNat::one())) }
                    else if let DagNode::Repeat(j, g2) = &self.nodes[l as usize] { (*g2 == g).then(|| j.add(&k)) }
                    else { None };
                if let Some(nk) = fused_k {
                    let rep = self.intern_req(DagNode::Repeat(nk, g))?;
                    return Ok((self.intern_req(DagNode::App(rep, rx))?, 1));
                }
            }
        }
        Ok((self.intern_req(DagNode::App(l, r))?, 0))
    }

    pub(crate) fn fold_repeat(&mut self, k: &SymNat, g: DagId) -> Result<Option<DagId>, DagStatus> {
        match self.nodes[g as usize].clone() {
            DagNode::Nat(m) => Ok(Some(self.intern_req(DagNode::Nat(if m.is_zero() || m.is_one() || k.is_one() { m } else { m.pow(k) }))?)),
            DagNode::AddK(m) => Ok(Some(self.intern_req(DagNode::AddK(k.mul(&m)))?)),
            DagNode::Repeat(j, h) => {
                let p = k.mul(&j);
                Ok(Some(if p.is_zero() { self.intern_identity()? } else { self.intern_req(DagNode::Repeat(p, h))? }))
            }
            DagNode::DropLam(m, _) if !m.is_zero() => Ok(Some(g)),
            DagNode::Lam(b) => {
                if matches!(self.nodes[b as usize], DagNode::Var(0)) || !self.uses_index(b, 0) { return Ok(Some(g)); }
                if matches!(self.nodes[b as usize], DagNode::Lam(b2) if matches!(self.nodes[b2 as usize], DagNode::Var(1))) {
                    if k.is_one() { return Ok(Some(g)); }
                    let v0 = self.intern_req(DagNode::Var(0))?;
                    let dl = self.intern_req(DagNode::DropLam(k.clone(), v0))?;
                    return Ok(Some(self.intern_req(DagNode::Lam(dl))?));
                }
                if let Some(m) = self.match_nat_wrapper_lam(b) {
                    if m.is_zero() { let v0 = self.intern_req(DagNode::Var(0))?; let l1 = self.intern_req(DagNode::Lam(v0))?; return Ok(Some(self.intern_req(DagNode::Lam(l1))?)); }
                    if m.is_one() {
                        let (v0, v1) = (self.intern_req(DagNode::Var(0))?, self.intern_req(DagNode::Var(1))?);
                        let app = self.intern_req(DagNode::App(v1, v0))?;
                        let l1 = self.intern_req(DagNode::Lam(app))?;
                        return Ok(Some(self.intern_req(DagNode::Lam(l1))?));
                    }
                    let p = if k.is_one() { m } else { m.pow(k) };
                    if p.to_u64().is_some_and(|v| v <= self.max_nat_expand) { return Ok(Some(self.church_nat_dag(&p)?)); }
                    let v0 = self.intern_req(DagNode::Var(0))?;
                    let rep = self.intern_req(DagNode::Repeat(p, v0))?;
                    return Ok(Some(self.intern_req(DagNode::Lam(rep))?));
                }
                Ok(None)
            }
            _ => Ok(None),
        }
    }

    fn match_nat_wrapper_lam(&self, b: DagId) -> Option<SymNat> {
        match &self.nodes[b as usize] {
            DagNode::App(f, x) if matches!(self.nodes[*x as usize], DagNode::Var(0)) => match &self.nodes[*f as usize] { DagNode::Nat(m) => Some(m.clone()), _ => None },
            DagNode::Repeat(m, x) if matches!(self.nodes[*x as usize], DagNode::Var(0)) => Some(m.clone()),
            DagNode::Lam(b2) => match self.nodes[*b2 as usize] {
                DagNode::App(f, x) if matches!(self.nodes[x as usize], DagNode::Var(0)) => match &self.nodes[f as usize] {
                    DagNode::Var(1) => Some(SymNat::one()),
                    DagNode::Repeat(m, g) if matches!(self.nodes[*g as usize], DagNode::Var(1)) => Some(m.clone()),
                    _ => None,
                },
                _ => None,
            },
            _ => None,
        }
    }

    /// Match `λn. n Nat(b)`.
    pub(crate) fn match_tetrate_step(&self, g: DagId) -> Option<SymNat> {
        let DagNode::Lam(b) = self.nodes[g as usize] else { return None; };
        let DagNode::App(l, r) = self.nodes[b as usize] else { return None; };
        if !matches!(self.nodes[l as usize], DagNode::Var(0)) { return None; }
        match &self.nodes[r as usize] { DagNode::Nat(base) => Some(base.clone()), _ => None }
    }

    /// Pure-beta exact fold of `Repeat(k >= 2, λn. n Nat(base)) a`.
    pub(crate) fn fold_tetrate(&mut self, base: &SymNat, k: &SymNat, a: DagId) -> Result<Option<DagId>, DagStatus> {
        let top = match &self.nodes[a as usize] {
            DagNode::Nat(t) => t.clone(),
            DagNode::Lam(b) if matches!(self.nodes[*b as usize], DagNode::Var(0)) => SymNat::one(),
            DagNode::Lam(b) if matches!(self.nodes[*b as usize], DagNode::Lam(b2) if matches!(self.nodes[b2 as usize], DagNode::Var(0))) => SymNat::zero(),
            _ => return Ok(None),
        };
        if base.is_zero() {
            let odd = k.modulo(2) == 1;
            let is_id = if top.is_zero() { odd } else { !odd };
            return Ok(Some(if is_id { self.intern_identity()? } else { self.intern_req(DagNode::Nat(SymNat::zero()))? }));
        }
        if base.is_one() { return Ok(Some(self.intern_req(DagNode::Nat(SymNat::one()))?)); }
        Ok(Some(self.intern_req(DagNode::Nat(base.tetrate(k, &top)))?))
    }

    /// Match general Kleene step `λg h. h (g F)` with `0, 1 ∉ FV(F)`.
    pub(crate) fn match_kleene_step(&self, g: DagId) -> Option<DagId> {
        let DagNode::App(h, inner) = self.nodes[self.peel_lams(g, 2)? as usize] else { return None; };
        if !matches!(self.nodes[h as usize], DagNode::Var(0)) { return None; }
        let DagNode::App(gv, f_id) = self.nodes[inner as usize] else { return None; };
        (matches!(self.nodes[gv as usize], DagNode::Var(1)) && !self.uses_index(f_id, 0) && !self.uses_index(f_id, 1)).then_some(f_id)
    }

    /// Match canonical `Helper::Pred = λn f x. n (λg h. h (g f)) (λu. x) (λu. u)`.
    pub(crate) fn is_whole_pred(&self, g: DagId) -> bool {
        let Some(body) = self.peel_lams(g, 3) else { return false; };
        let DagNode::App(a12, a3) = self.nodes[body as usize] else { return false; };
        let DagNode::App(a1, a2) = self.nodes[a12 as usize] else { return false; };
        let DagNode::App(n, kstep) = self.nodes[a1 as usize] else { return false; };
        matches!(self.nodes[n as usize], DagNode::Var(2))
            && matches!(self.nodes[a3 as usize], DagNode::Lam(u) if matches!(self.nodes[u as usize], DagNode::Var(0)))
            && matches!(self.nodes[a2 as usize], DagNode::Lam(u) if matches!(self.nodes[u as usize], DagNode::Var(1)))
            && self.match_kleene_step(kstep).is_some_and(|f| matches!(self.nodes[f as usize], DagNode::Var(3)))
    }

    fn peel_lams(&self, mut id: DagId, n: usize) -> Option<DagId> {
        for _ in 0..n { let DagNode::Lam(b) = self.nodes[id as usize] else { return None; }; id = b; }
        Some(id)
    }

    fn match_pair_shift_body(&self, body: DagId, p_idx: u32, v_idx: u32, u_idx: u32) -> Option<(DagId, bool)> {
        let DagNode::App(pa, b) = self.nodes[body as usize] else { return None; };
        let DagNode::App(p, a) = self.nodes[pa as usize] else { return None; };
        if !matches!(self.nodes[p as usize], DagNode::Var(v) if v == p_idx) { return None; }
        let (f, swapped) = match (self.nodes[a as usize].clone(), self.nodes[b as usize].clone()) {
            (DagNode::Var(v), DagNode::App(f, arg)) if v == v_idx && matches!(self.nodes[arg as usize], DagNode::Var(w) if w == v_idx) => (f, false),
            (DagNode::App(f, arg), DagNode::Var(u)) if u == u_idx && matches!(self.nodes[arg as usize], DagNode::Var(w) if w == u_idx) => (f, true),
            _ => return None,
        };
        (0..4).all(|i| !self.uses_index(f, i)).then_some((f, swapped))
    }

    /// Match curried pair-shift `λc p. c (λu v. p v (F v))` or `λc p. c (λu v. p (F u) u)`.
    pub(crate) fn match_pair_shift_curried(&self, g: DagId) -> Option<(DagId, bool)> {
        let DagNode::App(c, inner) = self.nodes[self.peel_lams(g, 2)? as usize] else { return None; };
        if !matches!(self.nodes[c as usize], DagNode::Var(1)) { return None; }
        self.match_pair_shift_body(self.peel_lams(inner, 2)?, 2, 0, 1)
    }

    /// Match CPS pair-shift `λc. c (λu v p. p v (F v))` or `λc. c (λu v p. p (F u) u)`.
    pub(crate) fn match_pair_shift_cps(&self, g: DagId) -> Option<(DagId, bool)> {
        let DagNode::App(c, inner) = self.nodes[self.peel_lams(g, 1)? as usize] else { return None; };
        if !matches!(self.nodes[c as usize], DagNode::Var(0)) { return None; }
        self.match_pair_shift_body(self.peel_lams(inner, 3)?, 0, 1, 2)
    }

    pub(crate) fn match_church_pair(&self, a: DagId) -> Option<(DagId, DagId)> {
        let DagNode::Lam(b) = self.nodes[a as usize] else { return None; };
        let DagNode::App(px, y) = self.nodes[b as usize] else { return None; };
        let DagNode::App(p, x) = self.nodes[px as usize] else { return None; };
        (matches!(self.nodes[p as usize], DagNode::Var(0)) && !self.uses_index(x, 0) && !self.uses_index(y, 0)).then_some((x, y))
    }

    pub(crate) fn build_pair_shift_curried(&mut self, k: &SymNat, fp: DagId, ap: DagId, swapped: bool) -> Result<DagId, DagStatus> {
        let k1 = k.pred().ok_or(DagStatus::ExpandLimit)?;
        let (v0, v1, v2) = (self.intern_req(DagNode::Var(0))?, self.intern_req(DagNode::Var(1))?, self.intern_req(DagNode::Var(2))?);
        let (fst, snd) = if swapped { (self.apply_repeat_n(k, fp, v1)?, self.apply_repeat_n(&k1, fp, v1)?) }
            else { (self.apply_repeat_n(&k1, fp, v0)?, self.apply_repeat_n(k, fp, v0)?) };
        let p_fst = self.intern_req(DagNode::App(v2, fst))?;
        let body = self.intern_req(DagNode::App(p_fst, snd))?;
        let lv = self.intern_req(DagNode::Lam(body))?;
        let luv = self.intern_req(DagNode::Lam(lv))?;
        let app = self.intern_req(DagNode::App(ap, luv))?;
        self.intern_req(DagNode::Lam(app))
    }

    pub(crate) fn build_pair_shift_cps(&mut self, k: &SymNat, fp: DagId, chosen: DagId, swapped: bool) -> Result<DagId, DagStatus> {
        let k1 = k.pred().ok_or(DagStatus::ExpandLimit)?;
        let v0 = self.intern_req(DagNode::Var(0))?;
        let (fst, snd) = if swapped { (self.apply_repeat_n(k, fp, chosen)?, self.apply_repeat_n(&k1, fp, chosen)?) }
            else { (self.apply_repeat_n(&k1, fp, chosen)?, self.apply_repeat_n(k, fp, chosen)?) };
        let p_fst = self.intern_req(DagNode::App(v0, fst))?;
        let body = self.intern_req(DagNode::App(p_fst, snd))?;
        self.intern_req(DagNode::Lam(body))
    }

    /// Iteratively convert a preorder [`Expr`] (De Bruijn levels) into a hash-consed [`DagId`].
    pub fn from_expr(&mut self, expr: &Expr, context: u64) -> Option<DagId> {
        let (mut frames, mut d) = (Vec::<(u64, u64, Option<DagId>)>::new(), context);
        for (i, node) in expr.nodes.iter().enumerate() {
            self.work = self.work.checked_add(usize::try_from(node.k).ok()?.checked_add(1)?)?;
            if self.work > self.max_work { return None; }
            d = d.checked_add(node.k)?;
            let mut cur = match &node.kind {
                NodeKind::App { .. } => { frames.push((d, node.k, None)); continue; }
                NodeKind::Var(v) => self.intern(DagNode::Var(u32::try_from(d.checked_sub(*v)?.checked_sub(1)?).ok()?))?,
                NodeKind::Nat(c) => self.intern(DagNode::Nat(SymNat::from_biguint(c.clone())))?,
            };
            let mut binders = node.k;
            loop {
                for _ in 0..binders { cur = self.intern(DagNode::Lam(cur))?; }
                match frames.last_mut() {
                    None => return (i + 1 == expr.nodes.len()).then_some(cur),
                    Some((depth, k, slot)) => match *slot {
                        None => { *slot = Some(cur); d = *depth; break; }
                        Some(left) => { binders = *k; frames.pop(); cur = self.intern(DagNode::App(left, cur))?; }
                    },
                }
            }
        }
        None
    }

    /// Iteratively serialize a [`DagId`] back to a preorder [`Expr`], bounded by `max_nodes`.
    /// Handles [`DagNode::DropLam`] with exact De Bruijn levels via `(local_d, drops)`.
    #[must_use]
    pub fn to_expr(&self, root: DagId, context: u64, max_nodes: usize) -> Option<Expr> {
        enum Emit { Visit(DagId, u64), PatchRight(usize), PopDrops(usize) }
        let (mut out, mut drops, mut stack) = (Vec::<Node>::new(), Vec::<(u64, u64)>::new(), vec![Emit::Visit(root, context)]);
        while let Some(step) = stack.pop() {
            match step {
                Emit::PatchRight(pos) => { let len = out.len(); if let NodeKind::App { right } = &mut out[pos].kind { *right = len; } }
                Emit::PopDrops(saved) => drops.truncate(saved),
                Emit::Visit(mut id, mut local_d) => {
                    if out.len() >= max_nodes { return None; }
                    let (saved, mut k) = (drops.len(), 0u64);
                    loop {
                        match &self.nodes[id as usize] {
                            DagNode::Lam(b) => { k = k.checked_add(1)?; local_d = local_d.checked_add(1)?; id = *b; }
                            DagNode::DropLam(m, b) => { let mv = m.to_u64()?; k = k.checked_add(mv)?; if mv > 0 { drops.push((local_d, mv)); } id = *b; }
                            _ => break,
                        }
                    }
                    match &self.nodes[id as usize] {
                        DagNode::Var(idx) if u64::from(*idx) < local_d => {
                            let lvl_local = local_d - 1 - u64::from(*idx);
                            let mut shift = 0u64;
                            for &(at_d, cnt) in &drops { if at_d <= lvl_local { shift = shift.checked_add(cnt)?; } }
                            out.push(Node { k, kind: NodeKind::Var(lvl_local.checked_add(shift)?) });
                            drops.truncate(saved);
                        }
                        DagNode::Nat(sn) => { out.push(Node { k, kind: NodeKind::Nat(sn.to_biguint_bounded(MAX_EAGER_BITS)?) }); drops.truncate(saved); }
                        DagNode::App(l, r) => {
                            let pos = out.len();
                            out.push(Node { k, kind: NodeKind::App { right: 0 } });
                            stack.extend([Emit::PopDrops(saved), Emit::Visit(*r, local_d), Emit::PatchRight(pos), Emit::Visit(*l, local_d)]);
                        }
                        _ => return None,
                    }
                }
            }
        }
        Some(Expr { nodes: out })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::eval::{eval_expr, EvalBudget};
    use num_bigint::BigUint;
    use pimp_codec::{decode_eid_u64, encode_eid};

    fn app_e(l: Expr, r: Expr) -> Expr {
        let mut nodes = vec![Node { k: 0, kind: NodeKind::App { right: 1 + l.nodes.len() } }];
        for mut n in l.nodes { if let NodeKind::App { right } = &mut n.kind { *right += 1; } nodes.push(n); }
        let off = nodes.len();
        for mut n in r.nodes { if let NodeKind::App { right } = &mut n.kind { *right += off; } nodes.push(n); }
        Expr { nodes }
    }
    fn lam_e(k: u64, mut e: Expr) -> Expr { e.nodes[0].k += k; e }
    fn var_e(v: u64) -> Expr { Expr { nodes: vec![Node { k: 0, kind: NodeKind::Var(v) }] } }
    fn nat_e(n: BigUint) -> Expr { Expr { nodes: vec![Node { k: 0, kind: NodeKind::Nat(n) }] } }
    fn pred_e() -> Expr {
        let kstep = lam_e(2, app_e(var_e(4), app_e(var_e(3), var_e(1))));
        lam_e(3, app_e(app_e(app_e(var_e(0), kstep), lam_e(1, var_e(2))), lam_e(1, var_e(3))))
    }

    #[test]
    fn apply_nat_head_reduce_and_nat_wrapper_fold_eid_parity() {
        let mut dag = DagEngine::new(20_000, 64);
        let r1 = dag.normalize_expr(&app_e(nat_e(5u32.into()), app_e(nat_e(2u32.into()), nat_e(3u32.into()))), 0);
        assert_eq!((r1.status, r1.sym_nat), (DagStatus::Normal, Some(SymNat::from_u64(59_049))));
        assert!(r1.work < 30, "work={}", r1.work);

        let r2 = dag.normalize_expr(&lam_e(1, app_e(nat_e(6u32.into()), app_e(lam_e(1, nat_e(7u32.into())), var_e(0)))), 0);
        assert_eq!(r2.status, DagStatus::Normal);
        assert!(r2.work < 30, "work={}", r2.work);

        let e22 = app_e(nat_e(2u32.into()), lam_e(1, app_e(nat_e(2u32.into()), var_e(0))));
        let (d22, ref22) = (dag.normalize_expr(&e22, 0), eval_expr(&e22, 0, EvalBudget::default()));
        assert_eq!(encode_eid(d22.expr.as_ref().unwrap(), 0).unwrap(), encode_eid(&ref22.term.to_expr(0).unwrap(), 0).unwrap());

        for e in [
            app_e(nat_e(10u32.into()), lam_e(1, app_e(nat_e(3u32.into()), var_e(0)))),
            app_e(nat_e(7u32.into()), lam_e(1, app_e(nat_e(7u32.into()), var_e(0)))),
            app_e(decode_eid_u64(6, 0).unwrap(), lam_e(1, app_e(nat_e(15u32.into()), var_e(0)))),
            app_e(app_e(nat_e(11u32.into()), lam_e(1, app_e(nat_e(3u32.into()), var_e(0)))), decode_eid_u64(0, 0).unwrap()),
        ] {
            let r = dag.normalize_expr(&e, 0);
            assert_eq!(r.status, DagStatus::Normal);
            assert!(r.work < 40, "work={}", r.work);
        }
    }

    #[test]
    fn droplam_k_tower_tetrate_pred_sub_and_pair_shift() {
        let (mut dag, k_comb, id) = (DagEngine::new(20_000, 64), lam_e(2, var_e(0)), decode_eid_u64(0, 0).unwrap());
        let rk66 = dag.normalize_expr(&app_e(app_e(app_e(nat_e(6u32.into()), nat_e(6u32.into())), k_comb.clone()), id.clone()), 0);
        assert_eq!(rk66.status, DagStatus::Normal);
        assert!(rk66.work < 50, "work={}", rk66.work);
        assert_eq!(rk66.expr.unwrap().nodes, vec![Node { k: 46_657, kind: NodeKind::Var(46_656) }]);

        // DropLam with outer bound var: λx. (2 K_depth1) (λy. x y) -> λx. λ_1 λ_2 λy. x y (x=0, y=3)
        let k_d1 = lam_e(2, var_e(1));
        let dl_outer = lam_e(1, app_e(app_e(nat_e(2u32.into()), k_d1), lam_e(1, app_e(var_e(0), var_e(1)))));
        let r_dlo = dag.normalize_expr(&dl_outer, 0);
        assert_eq!(r_dlo.status, DagStatus::Normal);
        assert_eq!(r_dlo.expr.unwrap().nodes, vec![
            Node { k: 4, kind: NodeKind::App { right: 2 } }, Node { k: 0, kind: NodeKind::Var(0) }, Node { k: 0, kind: NodeKind::Var(3) },
        ]);

        let huge = BigUint::from(10u32).pow(100);
        assert_eq!(dag.normalize_expr(&app_e(app_e(nat_e(huge.clone()), k_comb), id.clone()), 0).expr, None);

        let r_pred = dag.normalize_expr(&app_e(pred_e(), nat_e(huge.clone())), 0);
        assert_eq!((r_pred.status, r_pred.sym_nat), (DagStatus::Normal, Some(SymNat::from_biguint(&huge - 1u32))));
        assert!(r_pred.work < 200, "pred work={}", r_pred.work);

        let r_sub = dag.normalize_expr(&app_e(app_e(nat_e(1000u32.into()), pred_e()), nat_e(huge.clone())), 0);
        assert_eq!((r_sub.status, r_sub.sym_nat), (DagStatus::Normal, Some(SymNat::from_biguint(&huge - 1000u32))));
        assert!(r_sub.work < 200, "sub work={}", r_sub.work);

        let r_tet = dag.normalize_expr(&app_e(app_e(nat_e(huge.clone()), lam_e(1, app_e(var_e(0), nat_e(2u32.into())))), nat_e(1u32.into())), 0);
        assert_eq!((r_tet.status, r_tet.sym_nat.as_ref().unwrap().modulo(1000)), (DagStatus::Normal, 736));
        assert!(r_tet.work < 200, "tet work={}", r_tet.work);

        let tet0_even = app_e(app_e(nat_e(100u32.into()), lam_e(1, app_e(var_e(0), nat_e(0u32.into())))), nat_e(1u32.into()));
        assert_eq!(dag.normalize_expr(&tet0_even, 0).expr, Some(id));
        let tet0_odd = app_e(app_e(nat_e(101u32.into()), lam_e(1, app_e(var_e(0), nat_e(0u32.into())))), nat_e(1u32.into()));
        assert_eq!(dag.normalize_expr(&tet0_odd, 0).sym_nat, Some(SymNat::zero()));

        let pair0 = lam_e(1, app_e(app_e(var_e(2), var_e(1)), var_e(1)));
        let fst = lam_e(2, var_e(2));
        let phi_cur = lam_e(2, app_e(var_e(2), lam_e(2, app_e(app_e(var_e(3), var_e(5)), app_e(var_e(0), var_e(5))))));
        let phi_cps = lam_e(1, app_e(var_e(2), lam_e(3, app_e(app_e(var_e(5), var_e(4)), app_e(var_e(0), var_e(4))))));
        for phi in [phi_cur, phi_cps] {
            let r_pp = dag.normalize_expr(&lam_e(2, app_e(app_e(app_e(nat_e(huge.clone()), phi), pair0.clone()), fst.clone())), 0);
            assert_eq!((r_pp.status, r_pp.sym_nat), (DagStatus::Normal, Some(SymNat::from_biguint(&huge - 1u32))));
            assert!(r_pp.work < 200, "pair-shift work={}", r_pp.work);
        }
    }
}
