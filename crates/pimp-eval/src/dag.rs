//! Hash-consed iterative Call-by-Need / Normal-Order DAG evaluator for Pimp.
//!
//! Zero Rust recursion in conversion, shifting, substitution, head reduction, and
//! full normalization. Zero floating-point arithmetic (`0` floats). `wasm32`-clean.

use crate::sym_nat::{SymNat, MAX_EAGER_BITS};
use pimp_codec::{Expr, Node, NodeKind};
use std::collections::{HashMap, HashSet};

/// Compact node handle into [`DagEngine`].
pub type DagId = u32;

/// Hash-consed DAG node with 0-based De Bruijn indices and symbolic Church numerals.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum DagNode {
    Var(u32), Lam(DagId), App(DagId, DagId),
    Nat(SymNat), Repeat(SymNat, DagId), AddK(SymNat), Acc(SymNat),
}

/// Static metadata computed once per interned node for `O(1)` short-circuits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DagInfo { pub free: u32, pub normal: bool, pub nodes: u64 }

/// Outcome of DAG normalization.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DagStatus { Normal, Cycle, WorkLimit, ExpandLimit }

/// Full result of [`DagEngine::normalize_expr`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DagResult {
    pub status: DagStatus, pub root: DagId, pub expr: Option<Expr>,
    pub sym_nat: Option<SymNat>, pub work: usize, pub steps: u64,
}

#[derive(Clone, Copy, Hash, PartialEq, Eq)]
enum Op { Head(DagId), Normal(DagId), Sub(DagId, DagId, u32), Lift(DagId, u32, u32) }

#[derive(Clone, Copy, Debug)]
enum CacheEntry { InProgress, Done(DagId, u64) }

enum Task {
    Ask(Op), Save(Op), Apply(DagId), ApplyAddK(SymNat), ApplyRepeat(SymNat, DagId),
    ExpandNat(u64), HeadOfResult, Strong, BuildRepeat(SymNat), WrapRepeat(SymNat),
    Abstract, Pair(Op, bool), Join(DagId, u64, bool), Add(u64),
}

/// Hash-consed iterative normal-order evaluator with Church `Nat` + `Repeat` fusion.
#[derive(Default)]
pub struct DagEngine {
    max_work: usize, max_nat_expand: u64, work: usize,
    nodes: Vec<DagNode>, meta: Vec<DagInfo>, ids: HashMap<DagNode, DagId>,
    sub_cache: HashMap<(DagId, DagId, u32), CacheEntry>,
    lift_cache: HashMap<(DagId, u32, u32), CacheEntry>,
    head_cache: HashMap<DagId, CacheEntry>,
    normal_cache: HashMap<DagId, CacheEntry>,
    tasks: Vec<Task>,
}

impl DagEngine {
    #[must_use]
    pub fn new(max_work: usize, max_nat_expand: u64) -> Self { Self { max_work, max_nat_expand, ..Self::default() } }

    pub fn set_limits(&mut self, max_work: usize, max_nat_expand: u64) { self.max_work = max_work; self.max_nat_expand = max_nat_expand; }

    pub fn reset(&mut self) {
        self.nodes.clear(); self.meta.clear(); self.ids.clear();
        self.sub_cache.clear(); self.lift_cache.clear(); self.head_cache.clear(); self.normal_cache.clear();
        self.tasks.clear(); self.work = 0;
    }

    #[must_use]
    pub fn node(&self, id: DagId) -> &DagNode { &self.nodes[id as usize] }
    #[must_use]
    pub fn info(&self, id: DagId) -> DagInfo { self.meta[id as usize] }
    #[must_use]
    pub fn nodes(&self) -> &[DagNode] { &self.nodes }

    /// Hash-cons a [`DagNode`] and compute its [`DagInfo`] once.
    pub fn intern(&mut self, node: DagNode) -> Option<DagId> {
        if let Some(&id) = self.ids.get(&node) { return Some(id); }
        let info = match &node {
            DagNode::Var(v) => DagInfo { free: v.checked_add(1)?, normal: true, nodes: 1 },
            DagNode::Nat(_) | DagNode::AddK(_) | DagNode::Acc(_) => DagInfo { free: 0, normal: true, nodes: 1 },
            DagNode::Lam(b) => { let x = self.meta[*b as usize]; DagInfo { free: x.free.saturating_sub(1), normal: x.normal, nodes: x.nodes.saturating_add(1) } }
            DagNode::Repeat(k, g) => { let x = self.meta[*g as usize]; DagInfo { free: x.free, normal: !k.is_zero() && x.normal && !self.is_collapsible_repeat_fn(*g), nodes: x.nodes.saturating_add(1) } }
            DagNode::App(l, r) => { let (x, y) = (self.meta[*l as usize], self.meta[*r as usize]); DagInfo { free: x.free.max(y.free), normal: x.normal && y.normal && self.is_app_normal(*l, *r), nodes: x.nodes.saturating_add(y.nodes).saturating_add(1) } }
        };
        let id = DagId::try_from(self.nodes.len()).ok()?;
        self.ids.insert(node.clone(), id); self.nodes.push(node); self.meta.push(info);
        Some(id)
    }

    fn uses_index(&self, root: DagId, target: u32) -> bool {
        if self.meta[root as usize].free <= target { return false; }
        let (mut stack, mut seen) = (vec![(root, target)], HashSet::new());
        while let Some((id, d)) = stack.pop() {
            if self.meta[id as usize].free <= d || !seen.insert((id, d)) { continue; }
            match self.nodes[id as usize] {
                DagNode::Var(v) if v == d => return true,
                DagNode::Lam(b) => match d.checked_add(1) { Some(d1) => stack.push((b, d1)), None => return true },
                DagNode::App(l, r) => stack.extend([(r, d), (l, d)]),
                DagNode::Repeat(_, g) => stack.push((g, d)),
                _ => {}
            }
        }
        false
    }

    fn is_collapsible_repeat_fn(&self, g: DagId) -> bool {
        match &self.nodes[g as usize] {
            DagNode::Nat(_) | DagNode::AddK(_) | DagNode::Repeat(_, _) => true,
            DagNode::Lam(b) => matches!(self.nodes[*b as usize], DagNode::Var(0)) || !self.uses_index(*b, 0),
            _ => false,
        }
    }

    fn is_app_normal(&self, l: DagId, r: DagId) -> bool {
        match &self.nodes[l as usize] {
            DagNode::Lam(_) | DagNode::Nat(_) => return false,
            DagNode::AddK(_) if matches!(self.nodes[r as usize], DagNode::Acc(_)) => return false,
            DagNode::Repeat(k, _) if k.is_zero() || k.is_one() => return false,
            _ => {}
        }
        if let DagNode::App(rf, _) = self.nodes[r as usize] {
            if let DagNode::Repeat(_, g) = &self.nodes[rf as usize] {
                if l == *g || matches!(&self.nodes[l as usize], DagNode::Repeat(_, g2) if g2 == g) { return false; }
            }
        }
        true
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
    #[must_use]
    pub fn to_expr(&self, root: DagId, context: u64, max_nodes: usize) -> Option<Expr> {
        enum Emit { Visit(DagId, u64), PatchRight(usize) }
        let (mut out, mut stack) = (Vec::<Node>::new(), vec![Emit::Visit(root, context)]);
        while let Some(step) = stack.pop() {
            match step {
                Emit::PatchRight(pos) => { let len = out.len(); if let NodeKind::App { right } = &mut out[pos].kind { *right = len; } }
                Emit::Visit(mut id, d) => {
                    if out.len() >= max_nodes { return None; }
                    let mut k = 0u64;
                    while let DagNode::Lam(b) = self.nodes[id as usize] { k = k.checked_add(1)?; id = b; }
                    let d_in = d.checked_add(k)?;
                    match &self.nodes[id as usize] {
                        DagNode::Var(idx) if u64::from(*idx) < d_in => out.push(Node { k, kind: NodeKind::Var(d_in - 1 - u64::from(*idx)) }),
                        DagNode::Nat(sn) => out.push(Node { k, kind: NodeKind::Nat(sn.to_biguint_bounded(MAX_EAGER_BITS)?) }),
                        DagNode::App(l, r) => { let pos = out.len(); out.push(Node { k, kind: NodeKind::App { right: 0 } }); stack.extend([Emit::Visit(*r, d_in), Emit::PatchRight(pos), Emit::Visit(*l, d_in)]); }
                        _ => return None,
                    }
                }
            }
        }
        Some(Expr { nodes: out })
    }

    /// Normalize a canonical [`Expr`] to normal form with cycle detection and Church fusion.
    pub fn normalize_expr(&mut self, expr: &Expr, context: u64) -> DagResult {
        self.reset();
        let Some(root) = self.from_expr(expr, context) else {
            let status = if self.work > self.max_work { DagStatus::WorkLimit } else { DagStatus::ExpandLimit };
            return DagResult { status, root: 0, expr: None, sym_nat: None, work: self.work, steps: 0 };
        };
        match self.drive(root) {
            Ok((nf, steps)) => DagResult {
                status: DagStatus::Normal, root: nf, expr: self.to_expr(nf, context, self.max_work.min(8_192)),
                sym_nat: self.extract_sym_nat(nf), work: self.work, steps,
            },
            Err(status) => DagResult { status, root, expr: None, sym_nat: None, work: self.work, steps: 0 },
        }
    }

    /// Evaluate any [`Expr`] as an exact [`SymNat`] via `O(1)` Church readout `M AddK(1) Acc(0)`.
    pub fn eval_as_sym_nat(&mut self, expr: &Expr, context: u64) -> Option<SymNat> {
        self.reset();
        let root = self.from_expr(expr, context)?;
        self.eval_id_as_sym_nat(root)
    }

    /// Probe an already-interned [`DagId`] as an exact [`SymNat`] (`App(App(root, AddK(1)), Acc(0))`)
    /// without resetting the DAG arena or re-parsing.
    pub fn eval_id_as_sym_nat(&mut self, root: DagId) -> Option<SymNat> {
        let node = self.nodes.get(root as usize)?;
        if let Some(n) = self.extract_sym_nat(root) { return Some(n); }
        if matches!(node, DagNode::Var(_)) { return None; }
        self.work = 0;
        let add1 = self.intern(DagNode::AddK(SymNat::one()))?;
        let acc0 = self.intern(DagNode::Acc(SymNat::zero()))?;
        let app1 = self.intern(DagNode::App(root, add1))?;
        let probe = self.intern(DagNode::App(app1, acc0))?;
        let (res, _) = self.drive(probe).ok()?;
        match &self.nodes[res as usize] { DagNode::Acc(v) => Some(v.clone()), _ => None }
    }

    fn extract_sym_nat(&self, id: DagId) -> Option<SymNat> {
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

    fn intern_req(&mut self, node: DagNode) -> Result<DagId, DagStatus> { self.intern(node).ok_or(DagStatus::ExpandLimit) }
    fn intern_identity(&mut self) -> Result<DagId, DagStatus> { let v = self.intern_req(DagNode::Var(0))?; self.intern_req(DagNode::Lam(v)) }

    fn lookup_cache(&self, op: Op) -> Option<CacheEntry> {
        match op {
            Op::Head(t) => self.head_cache.get(&t).copied(),
            Op::Normal(t) => self.normal_cache.get(&t).copied(),
            Op::Sub(t, a, i) => self.sub_cache.get(&(t, a, i)).copied(),
            Op::Lift(t, d, i) => self.lift_cache.get(&(t, d, i)).copied(),
        }
    }

    fn set_cache(&mut self, op: Op, entry: CacheEntry) {
        match op {
            Op::Head(t) => { self.head_cache.insert(t, entry); }
            Op::Normal(t) => { self.normal_cache.insert(t, entry); }
            Op::Sub(t, a, i) => { self.sub_cache.insert((t, a, i), entry); }
            Op::Lift(t, d, i) => { self.lift_cache.insert((t, d, i), entry); }
        }
    }

    fn fuse_app(&mut self, l: DagId, r: DagId) -> Result<(DagId, u64), DagStatus> {
        if let (DagNode::AddK(k), DagNode::Acc(v)) = (&self.nodes[l as usize], &self.nodes[r as usize]) {
            let sum = v.add(k);
            return Ok((self.intern_req(DagNode::Acc(sum))?, 1));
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

    fn fold_repeat(&mut self, k: &SymNat, g: DagId) -> Result<Option<DagId>, DagStatus> {
        match self.nodes[g as usize].clone() {
            DagNode::Nat(m) => Ok(Some(self.intern_req(DagNode::Nat(if m.is_zero() || m.is_one() || k.is_one() { m } else { m.pow(k) }))?)),
            DagNode::AddK(m) => Ok(Some(self.intern_req(DagNode::AddK(k.mul(&m)))?)),
            DagNode::Repeat(j, h) => { let p = k.mul(&j); Ok(Some(if p.is_zero() { self.intern_identity()? } else { self.intern_req(DagNode::Repeat(p, h))? })) }
            DagNode::Lam(b) if matches!(self.nodes[b as usize], DagNode::Var(0)) || !self.uses_index(b, 0) => Ok(Some(g)),
            _ => Ok(None),
        }
    }

    fn drive(&mut self, root: DagId) -> Result<(DagId, u64), DagStatus> {
        use Task::*;
        self.tasks.clear();
        self.tasks.push(Ask(Op::Normal(root)));
        let mut ans = (root, 0u64);
        while let Some(task) = self.tasks.pop() {
            match task {
                Ask(op) => {
                    if self.work >= self.max_work { return Err(DagStatus::WorkLimit); }
                    self.work += 1;
                    let t = match op { Op::Head(t) | Op::Normal(t) | Op::Sub(t, _, _) | Op::Lift(t, _, _) => t };
                    let info = self.meta[t as usize];
                    let trivial = match op {
                        Op::Head(_) => info.normal || !matches!(self.nodes[t as usize], DagNode::App(..)),
                        Op::Normal(_) => info.normal,
                        Op::Lift(_, 0, _) => true,
                        Op::Sub(_, _, i) | Op::Lift(_, _, i) => info.free <= i,
                    };
                    if trivial { ans = (t, 0); continue; }
                    if let Some(entry) = self.lookup_cache(op) {
                        match entry {
                            CacheEntry::InProgress => return Err(DagStatus::Cycle),
                            CacheEntry::Done(id, steps) => { ans = (id, steps); continue; }
                        }
                    }
                    self.set_cache(op, CacheEntry::InProgress);
                    self.tasks.push(Save(op));
                    match op {
                        Op::Head(_) => {
                            let DagNode::App(l, r) = self.nodes[t as usize] else { return Err(DagStatus::ExpandLimit); };
                            self.tasks.extend([Apply(r), Ask(Op::Head(l))]);
                        }
                        Op::Normal(_) => self.tasks.extend([Strong, Ask(Op::Head(t))]),
                        Op::Sub(_, a, i) | Op::Lift(_, a, i) => {
                            let sub = matches!(op, Op::Sub(..));
                            let map = |x, c| if sub { Op::Sub(x, a, c) } else { Op::Lift(x, a, c) };
                            match self.nodes[t as usize].clone() {
                                DagNode::Var(v) if sub && v == i => self.tasks.push(Ask(Op::Lift(a, i, 0))),
                                DagNode::Var(v) => {
                                    let w = (if sub { v.checked_sub(1) } else { v.checked_add(a) }).ok_or(DagStatus::ExpandLimit)?;
                                    ans = (self.intern_req(DagNode::Var(w))?, 0);
                                }
                                DagNode::Lam(b) => self.tasks.extend([Abstract, Ask(map(b, i.checked_add(1).ok_or(DagStatus::ExpandLimit)?))]),
                                DagNode::App(l, r) => self.tasks.extend([Pair(map(r, i), false), Ask(map(l, i))]),
                                DagNode::Repeat(k, g) => self.tasks.extend([WrapRepeat(k), Ask(map(g, i))]),
                                _ => return Err(DagStatus::ExpandLimit),
                            }
                        }
                    }
                }
                Save(op) => self.set_cache(op, CacheEntry::Done(ans.0, ans.1)),
                Apply(a) => match self.nodes[ans.0 as usize].clone() {
                    DagNode::Lam(b) => self.tasks.extend([Add(ans.1.saturating_add(1)), HeadOfResult, Ask(Op::Sub(b, a, 0))]),
                    DagNode::AddK(k) => self.tasks.extend([Add(ans.1), ApplyAddK(k), Ask(Op::Head(a))]),
                    DagNode::Nat(n) if n.is_zero() => ans = (self.intern_identity()?, ans.1.saturating_add(1)),
                    DagNode::Nat(n) => {
                        if let Some(folded) = self.fold_repeat(&n, a)? { ans = (folded, ans.1.saturating_add(1)); }
                        else if let Some(nv) = n.to_u64().filter(|&v| v <= self.max_nat_expand) {
                            self.tasks.extend([Add(ans.1.saturating_add(1)), ExpandNat(nv), Ask(Op::Lift(a, 1, 0))]);
                        } else { ans = (self.intern_req(DagNode::Repeat(n, a))?, ans.1.saturating_add(1)); }
                    }
                    DagNode::Repeat(k, _) if k.is_zero() => self.tasks.extend([Add(ans.1.saturating_add(1)), Ask(Op::Head(a))]),
                    DagNode::Repeat(k, g) if k.is_one() => {
                        let app = self.intern_req(DagNode::App(g, a))?;
                        self.tasks.extend([Add(ans.1.saturating_add(1)), Ask(Op::Head(app))]);
                    }
                    DagNode::Repeat(k, g) => self.tasks.extend([Add(ans.1), ApplyRepeat(k, a), Ask(Op::Head(g))]),
                    _ => { let (id, extra) = self.fuse_app(ans.0, a)?; ans = (id, ans.1.saturating_add(extra)); }
                },
                ApplyAddK(k) => if let DagNode::Acc(v) = &self.nodes[ans.0 as usize] {
                    let sum = v.add(&k);
                    ans = (self.intern_req(DagNode::Acc(sum))?, ans.1.saturating_add(1));
                } else {
                    let addk = self.intern_req(DagNode::AddK(k))?;
                    ans.0 = self.intern_req(DagNode::App(addk, ans.0))?;
                },
                ApplyRepeat(k, a) => if let Some(folded) = self.fold_repeat(&k, ans.0)? {
                    ans = (folded, ans.1.saturating_add(1));
                    self.tasks.push(Apply(a));
                } else {
                    let rep = self.intern_req(DagNode::Repeat(k, ans.0))?;
                    let (fused, extra) = self.fuse_app(rep, a)?;
                    ans = (fused, ans.1.saturating_add(extra));
                },
                ExpandNat(nv) => {
                    let (f, mut body) = (ans.0, self.intern_req(DagNode::Var(0))?);
                    for _ in 0..nv { body = self.intern_req(DagNode::App(f, body))?; }
                    ans.0 = self.intern_req(DagNode::Lam(body))?;
                }
                HeadOfResult => self.tasks.push(Ask(Op::Head(ans.0))),
                Strong => {
                    if self.meta[ans.0 as usize].normal { continue; }
                    self.tasks.push(Add(ans.1));
                    match self.nodes[ans.0 as usize].clone() {
                        DagNode::Lam(b) => self.tasks.extend([Abstract, Ask(Op::Normal(b))]),
                        DagNode::App(l, r) => self.tasks.extend([Pair(Op::Normal(r), true), Ask(Op::Normal(l))]),
                        DagNode::Repeat(k, _) if k.is_zero() => ans = (self.intern_identity()?, 1),
                        DagNode::Repeat(k, g) => self.tasks.extend([BuildRepeat(k), Ask(Op::Normal(g))]),
                        _ => return Err(DagStatus::ExpandLimit),
                    }
                }
                BuildRepeat(k) => if let Some(folded) = self.fold_repeat(&k, ans.0)? {
                    ans = (folded, ans.1.saturating_add(1));
                } else { ans.0 = self.intern_req(DagNode::Repeat(k, ans.0))?; },
                WrapRepeat(k) => ans.0 = self.intern_req(DagNode::Repeat(k, ans.0))?,
                Abstract => ans.0 = self.intern_req(DagNode::Lam(ans.0))?,
                Pair(op, fuse) => self.tasks.extend([Join(ans.0, ans.1, fuse), Ask(op)]),
                Join(left, k, fuse) => {
                    let total = k.saturating_add(ans.1);
                    if fuse {
                        let (app, extra) = self.fuse_app(left, ans.0)?;
                        let steps = total.saturating_add(extra);
                        if self.meta[app as usize].normal { ans = (app, steps); }
                        else { self.tasks.extend([Add(steps), Ask(Op::Normal(app))]); }
                    } else { ans = (self.intern_req(DagNode::App(left, ans.0))?, total); }
                }
                Add(n) => ans.1 = ans.1.saturating_add(n),
            }
        }
        Ok(ans)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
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

    #[test]
    fn omega_cycle_in_few_ops() {
        let (w, mut dag) = (decode_eid_u64(6, 0).unwrap(), DagEngine::new(20_000, 64));
        let res = dag.normalize_expr(&app_e(w.clone(), w), 0);
        assert_eq!(res.status, DagStatus::Cycle);
        assert!(res.work < 30, "expected O(1) cycle detection, got work={}", res.work);
    }

    #[test]
    fn church_add_mul_succ_pow_huge_and_repeat_fusion() {
        let add = lam_e(4, app_e(app_e(var_e(0), var_e(2)), app_e(app_e(var_e(1), var_e(2)), var_e(3))));
        let mul = lam_e(3, app_e(var_e(0), app_e(var_e(1), var_e(2))));
        let succ = lam_e(3, app_e(var_e(1), app_e(app_e(var_e(0), var_e(1)), var_e(2))));
        let (a, mut dag) = (BigUint::from(10u32).pow(50), DagEngine::new(20_000, 64));
        let b = BigUint::from(3u32) * &a + 7u32;

        let sum_e = app_e(app_e(add, nat_e(a.clone())), nat_e(b.clone()));
        assert_eq!(dag.eval_as_sym_nat(&sum_e, 0), Some(SymNat::from_biguint(&a + &b)));
        let sum_nf = dag.normalize_expr(&sum_e, 0);
        assert_eq!((sum_nf.status, sum_nf.sym_nat), (DagStatus::Normal, Some(SymNat::from_biguint(&a + &b))));

        let prod_e = app_e(app_e(mul, nat_e(a.clone())), nat_e(b.clone()));
        assert_eq!(dag.eval_as_sym_nat(&prod_e, 0), Some(SymNat::from_biguint(&a * &b)));
        let prod_nf = dag.normalize_expr(&prod_e, 0);
        assert_eq!((prod_nf.status, prod_nf.sym_nat), (DagStatus::Normal, Some(SymNat::from_biguint(&a * &b))));

        let succ_nf = dag.normalize_expr(&app_e(succ, nat_e(a.clone())), 0);
        assert_eq!((succ_nf.status, succ_nf.sym_nat), (DagStatus::Normal, Some(SymNat::from_biguint(&a + 1u32))));

        let pow_nf = dag.normalize_expr(&app_e(nat_e(BigUint::from(100_000u32)), nat_e(BigUint::from(2u32))), 0);
        assert_eq!(pow_nf.status, DagStatus::Normal);
        assert_eq!(pow_nf.sym_nat.as_ref().unwrap().modulo(7), 2);
    }

    #[test]
    fn deep_1000_no_stack_overflow_and_pure_beta_zero_eta() {
        let (deep_lam, mut dag) = (Expr { nodes: vec![Node { k: 1_000, kind: NodeKind::Var(0) }] }, DagEngine::new(50_000, 64));
        let res = dag.normalize_expr(&deep_lam, 0);
        assert_eq!((res.status, res.expr), (DagStatus::Normal, Some(deep_lam)));

        let (id, mut deep_app) = (decode_eid_u64(0, 0).unwrap(), nat_e(BigUint::from(42u32)));
        for _ in 0..1_000 { deep_app = app_e(id.clone(), deep_app); }
        let res_app = dag.normalize_expr(&deep_app, 0);
        assert_eq!((res_app.status, res_app.sym_nat), (DagStatus::Normal, Some(SymNat::from_u64(42))));

        let e7 = decode_eid_u64(7, 0).unwrap();
        let r7 = dag.normalize_expr(&e7, 0);
        assert_eq!(r7.status, DagStatus::Normal);
        assert_eq!(encode_eid(r7.expr.as_ref().unwrap(), 0).unwrap(), BigUint::from(0u32));
        assert_eq!(dag.eval_id_as_sym_nat(r7.root), Some(SymNat::one()));

        // O(1) pure-beta constant-lambda fast path (open var v0 at context=1, n = 10^100).
        let huge = BigUint::from(10u32).pow(100);
        let const_lam = lam_e(1, var_e(0)); // λv1. v0 (v1 unused, v0 free at ctx=1)
        let r_const = dag.normalize_expr(&app_e(nat_e(huge), const_lam.clone()), 1);
        assert_eq!((r_const.status, r_const.steps, r_const.expr), (DagStatus::Normal, 1, Some(const_lam)));
        assert_eq!(dag.eval_id_as_sym_nat(r_const.root), None);
    }
}
