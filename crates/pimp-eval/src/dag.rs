//! Hash-consed iterative Call-by-Need / Normal-Order DAG evaluator for Pimp (`FastDag`).
//!
//! Zero Rust recursion in conversion, shifting, substitution, head reduction, and
//! full normalization. Zero floating-point arithmetic (`0` floats). `wasm32`-clean.

use crate::sym_nat::SymNat;
use pimp_codec::Expr;
use rustc_hash::FxHashMap;

/// Compact node handle into [`DagEngine`].
pub type DagId = u32;

/// Hash-consed DAG node with 0-based De Bruijn indices and symbolic Church numerals.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum DagNode {
    Var(u32), Lam(DagId), App(DagId, DagId),
    Nat(SymNat), Repeat(SymNat, DagId), AddK(SymNat), Acc(SymNat),
    /// `k` consecutive unused lambdas (`λ^k. lift(body, k, 0)`); `body` is unshifted.
    DropLam(SymNat, DagId),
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

#[derive(Clone, Copy, Debug, Default)]
enum CacheEntry { #[default] Empty, InProgress, Done(DagId, u64) }

enum Task {
    Ask(Op), Save(Op), Apply(DagId), ApplyNat(SymNat), ApplyAddK(SymNat), ApplyRepeat(SymNat, DagId),
    ApplyTetrate(SymNat, SymNat, DagId), ApplyPredRepeat(SymNat, DagId),
    ApplyPairShift2(SymNat, DagId, bool, DagId), FinishKleene(SymNat, DagId), BuildKleene(SymNat, DagId),
    FinishPairShift1(SymNat, DagId, bool), BuildPairShift1(SymNat, DagId, bool),
    BuildPairShift2(SymNat, DagId, bool), Unshift(u32), ExpandNat(u64), HeadOfResult, Strong,
    BuildRepeat(SymNat), NormalizeRepeatVar0(SymNat), WrapRepeat(SymNat), WrapDropLam(SymNat),
    Abstract, Pair(Op, bool), Join(DagId, u64, bool), Add(u64),
}

const ARENA_SHRINK_CAP: usize = 4_096;
const ARENA_RESET_LIMIT: usize = 262_144;

/// Hash-consed iterative normal-order evaluator with persistent arena and Church/Repeat fusion.
#[derive(Default)]
pub struct DagEngine {
    pub(crate) max_work: usize,
    pub(crate) max_nat_expand: u64,
    pub(crate) work: usize,
    pub(crate) nodes: Vec<DagNode>,
    pub(crate) meta: Vec<DagInfo>,
    ids: FxHashMap<DagNode, DagId>,
    sub_cache: FxHashMap<(DagId, DagId, u32), CacheEntry>,
    lift_cache: FxHashMap<(DagId, u32, u32), CacheEntry>,
    head_cache: Vec<CacheEntry>,
    normal_cache: Vec<CacheEntry>,
    tasks: Vec<Task>,
}

impl DagEngine {
    #[must_use]
    pub fn new(max_work: usize, max_nat_expand: u64) -> Self { Self { max_work, max_nat_expand, ..Self::default() } }

    pub fn set_limits(&mut self, max_work: usize, max_nat_expand: u64) {
        self.max_work = max_work;
        if self.max_nat_expand != max_nat_expand {
            self.max_nat_expand = max_nat_expand;
            self.head_cache.fill(CacheEntry::Empty);
            self.normal_cache.fill(CacheEntry::Empty);
        }
    }

    pub fn reset(&mut self) {
        self.nodes.clear(); self.meta.clear(); self.ids.clear();
        self.head_cache.clear(); self.normal_cache.clear();
        self.sub_cache.clear(); self.lift_cache.clear(); self.tasks.clear(); self.work = 0;
        if self.nodes.capacity() > ARENA_SHRINK_CAP {
            self.nodes.shrink_to(ARENA_SHRINK_CAP); self.meta.shrink_to(ARENA_SHRINK_CAP);
            self.head_cache.shrink_to(ARENA_SHRINK_CAP); self.normal_cache.shrink_to(ARENA_SHRINK_CAP);
        }
        if self.ids.capacity() > ARENA_SHRINK_CAP { self.ids.shrink_to(ARENA_SHRINK_CAP); }
        if self.sub_cache.capacity() > ARENA_SHRINK_CAP { self.sub_cache.shrink_to(ARENA_SHRINK_CAP); }
        if self.lift_cache.capacity() > ARENA_SHRINK_CAP { self.lift_cache.shrink_to(ARENA_SHRINK_CAP); }
    }

    fn begin_query(&mut self) {
        if self.nodes.len() >= ARENA_RESET_LIMIT || self.sub_cache.len() >= ARENA_RESET_LIMIT || self.lift_cache.len() >= ARENA_RESET_LIMIT {
            self.reset();
        }
        self.work = 0;
    }

    #[must_use] pub fn node(&self, id: DagId) -> &DagNode { &self.nodes[id as usize] }
    #[must_use] pub fn info(&self, id: DagId) -> DagInfo { self.meta[id as usize] }
    #[must_use] pub fn nodes(&self) -> &[DagNode] { &self.nodes }

    /// Hash-cons a [`DagNode`] and compute its [`DagInfo`] once.
    pub fn intern(&mut self, node: DagNode) -> Option<DagId> {
        if let Some(&id) = self.ids.get(&node) { return Some(id); }
        let info = match &node {
            DagNode::Var(v) => DagInfo { free: v.checked_add(1)?, normal: true, nodes: 1 },
            DagNode::Nat(_) | DagNode::AddK(_) | DagNode::Acc(_) => DagInfo { free: 0, normal: true, nodes: 1 },
            DagNode::Lam(b) => { let x = self.meta[*b as usize]; DagInfo { free: x.free.saturating_sub(1), normal: x.normal, nodes: x.nodes.saturating_add(1) } }
            DagNode::DropLam(k, b) => {
                let x = self.meta[*b as usize];
                DagInfo { free: x.free, normal: !k.is_zero() && x.normal && !matches!(self.nodes[*b as usize], DagNode::DropLam(..)), nodes: x.nodes.saturating_add(1) }
            }
            DagNode::Repeat(k, g) => {
                let x = self.meta[*g as usize];
                DagInfo { free: x.free, normal: !k.is_zero() && x.normal && !self.is_active_repeat_head(*g), nodes: x.nodes.saturating_add(1) }
            }
            DagNode::App(l, r) => {
                let (x, y) = (self.meta[*l as usize], self.meta[*r as usize]);
                DagInfo { free: x.free.max(y.free), normal: x.normal && y.normal && self.is_app_normal(*l, *r), nodes: x.nodes.saturating_add(y.nodes).saturating_add(1) }
            }
        };
        let id = DagId::try_from(self.nodes.len()).ok()?;
        self.ids.insert(node.clone(), id);
        self.nodes.push(node); self.meta.push(info);
        self.head_cache.push(CacheEntry::Empty); self.normal_cache.push(CacheEntry::Empty);
        Some(id)
    }

    /// Normalize a canonical [`Expr`] to normal form with cycle detection and Church fusion.
    pub fn normalize_expr(&mut self, expr: &Expr, context: u64) -> DagResult {
        self.begin_query();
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
        self.begin_query();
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

    pub(crate) fn intern_req(&mut self, node: DagNode) -> Result<DagId, DagStatus> { self.intern(node).ok_or(DagStatus::ExpandLimit) }
    pub(crate) fn intern_identity(&mut self) -> Result<DagId, DagStatus> { let v = self.intern_req(DagNode::Var(0))?; self.intern_req(DagNode::Lam(v)) }

    fn lookup_cache(&self, op: Op) -> CacheEntry {
        match op {
            Op::Head(t) => self.head_cache[t as usize],
            Op::Normal(t) => self.normal_cache[t as usize],
            Op::Sub(t, a, i) => self.sub_cache.get(&(t, a, i)).copied().unwrap_or(CacheEntry::Empty),
            Op::Lift(t, d, i) => self.lift_cache.get(&(t, d, i)).copied().unwrap_or(CacheEntry::Empty),
        }
    }

    fn set_cache(&mut self, op: Op, entry: CacheEntry) {
        match op {
            Op::Head(t) => self.head_cache[t as usize] = entry,
            Op::Normal(t) => self.normal_cache[t as usize] = entry,
            Op::Sub(t, a, i) => { self.sub_cache.insert((t, a, i), entry); }
            Op::Lift(t, d, i) => { self.lift_cache.insert((t, d, i), entry); }
        }
    }

    fn scrub_in_progress(&mut self) {
        for task in self.tasks.drain(..) {
            if let Task::Save(op) = task {
                match op {
                    Op::Head(t) => self.head_cache[t as usize] = CacheEntry::Empty,
                    Op::Normal(t) => self.normal_cache[t as usize] = CacheEntry::Empty,
                    Op::Sub(t, a, i) => { self.sub_cache.remove(&(t, a, i)); }
                    Op::Lift(t, d, i) => { self.lift_cache.remove(&(t, d, i)); }
                }
            }
        }
    }

    fn apply_nat_val(&mut self, n: SymNat, a: DagId, ans: &mut (DagId, u64)) -> Result<(), DagStatus> {
        if let Some(folded) = self.fold_repeat(&n, a)? { *ans = (folded, ans.1.saturating_add(1)); }
        else if let Some(nv) = n.to_u64().filter(|&v| v <= self.max_nat_expand) {
            self.tasks.extend([Task::Add(ans.1.saturating_add(1)), Task::ExpandNat(nv), Task::Ask(Op::Lift(a, 1, 0))]);
        } else { *ans = (self.intern_req(DagNode::Repeat(n, a))?, ans.1.saturating_add(1)); }
        Ok(())
    }

    fn peel_repeat_lam(&mut self, k: SymNat, g: DagId, a: DagId, steps: u64) -> Result<(), DagStatus> {
        let DagNode::Lam(b) = self.nodes[g as usize] else { return Err(DagStatus::ExpandLimit); };
        let k1 = k.pred().ok_or(DagStatus::ExpandLimit)?;
        let rem = self.intern_req(DagNode::Repeat(k1, g))?;
        let arg = self.intern_req(DagNode::App(rem, a))?;
        self.tasks.extend([Task::Add(steps.saturating_add(1)), Task::HeadOfResult, Task::Ask(Op::Sub(b, arg, 0))]);
        Ok(())
    }

    fn drive(&mut self, root: DagId) -> Result<(DagId, u64), DagStatus> {
        let res = self.drive_loop(root);
        if res.is_err() { self.scrub_in_progress(); }
        res
    }

    fn drive_loop(&mut self, root: DagId) -> Result<(DagId, u64), DagStatus> {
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
                    match self.lookup_cache(op) {
                        CacheEntry::Empty => {}
                        CacheEntry::InProgress => return Err(DagStatus::Cycle),
                        CacheEntry::Done(id, steps) => { ans = (id, steps); continue; }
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
                                DagNode::DropLam(k, b) => self.tasks.extend([WrapDropLam(k), Ask(map(b, i))]),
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
                    DagNode::DropLam(k, b) if k.is_zero() => { let app = self.intern_req(DagNode::App(b, a))?; self.tasks.extend([Add(ans.1), Ask(Op::Head(app))]); }
                    DagNode::DropLam(k, b) if k.is_one() => self.tasks.extend([Add(ans.1.saturating_add(1)), Ask(Op::Head(b))]),
                    DagNode::DropLam(k, b) => { let k1 = k.pred().ok_or(DagStatus::ExpandLimit)?; ans = (self.intern_req(DagNode::DropLam(k1, b))?, ans.1.saturating_add(1)); }
                    DagNode::AddK(k) => self.tasks.extend([Add(ans.1), ApplyAddK(k), Ask(Op::Head(a))]),
                    DagNode::Nat(n) if n.is_zero() => ans = (self.intern_identity()?, ans.1.saturating_add(1)),
                    DagNode::Nat(n) => if matches!(self.nodes[a as usize], DagNode::App(..)) {
                        self.tasks.extend([Add(ans.1), ApplyNat(n), Ask(Op::Head(a))]);
                    } else { self.apply_nat_val(n, a, &mut ans)?; },
                    DagNode::Repeat(k, _) if k.is_zero() => self.tasks.extend([Add(ans.1.saturating_add(1)), Ask(Op::Head(a))]),
                    DagNode::Repeat(k, g) if k.is_one() => { let app = self.intern_req(DagNode::App(g, a))?; self.tasks.extend([Add(ans.1.saturating_add(1)), Ask(Op::Head(app))]); }
                    DagNode::Repeat(k, g) => self.tasks.extend([Add(ans.1), ApplyRepeat(k, a), Ask(Op::Head(g))]),
                    _ => { let (id, extra) = self.fuse_app(ans.0, a)?; ans = (id, ans.1.saturating_add(extra)); }
                },
                ApplyNat(n) => { let a = ans.0; self.apply_nat_val(n, a, &mut ans)?; }
                ApplyAddK(k) => if let DagNode::Acc(v) = &self.nodes[ans.0 as usize] {
                    let sum = v.add(&k);
                    ans = (self.intern_req(DagNode::Acc(sum))?, ans.1.saturating_add(1));
                } else { let addk = self.intern_req(DagNode::AddK(k))?; ans.0 = self.intern_req(DagNode::App(addk, ans.0))?; },
                ApplyRepeat(k, a) => {
                    let g = ans.0;
                    if let Some(folded) = self.fold_repeat(&k, g)? {
                        ans = (folded, ans.1.saturating_add(1)); self.tasks.push(Apply(a));
                    } else if let Some(base) = self.match_tetrate_step(g) {
                        if let Some(res) = self.fold_tetrate(&base, &k, a)? { ans = (res, ans.1.saturating_add(1)); }
                        else if matches!(self.nodes[a as usize], DagNode::App(..)) { self.tasks.extend([Add(ans.1), ApplyTetrate(base, k, g), Ask(Op::Head(a))]); }
                        else { self.peel_repeat_lam(k, g, a, ans.1)?; }
                    } else if let Some(f_id) = self.match_kleene_step(g) {
                        let k1 = k.pred().ok_or(DagStatus::ExpandLimit)?;
                        let v0 = self.intern_req(DagNode::Var(0))?;
                        self.tasks.extend([Add(ans.1.saturating_add(1)), FinishKleene(k1, a), Ask(Op::Sub(f_id, v0, 0))]);
                    } else if self.is_whole_pred(g) {
                        if let Some(diff) = self.extract_church_sym_nat(a).and_then(|n| n.sat_sub(&k)) { ans = (self.church_nat_dag(&diff)?, ans.1.saturating_add(1)); }
                        else if matches!(self.nodes[a as usize], DagNode::App(..)) { self.tasks.extend([Add(ans.1), ApplyPredRepeat(k, g), Ask(Op::Head(a))]); }
                        else { self.peel_repeat_lam(k, g, a, ans.1)?; }
                    } else if let Some((f_id, swapped)) = self.match_pair_shift_curried(g) {
                        let v0 = self.intern_req(DagNode::Var(0))?;
                        self.tasks.extend([Add(ans.1.saturating_add(1)), FinishPairShift1(k, a, swapped), Ask(Op::Sub(f_id, v0, 0))]);
                    } else if let Some((f_id, swapped)) = self.match_pair_shift_cps(g) {
                        if let Some((x, y)) = self.match_church_pair(a) {
                            ans.0 = f_id;
                            self.tasks.extend([Add(ans.1.saturating_add(1)), BuildPairShift2(k, if swapped { x } else { y }, swapped), Unshift(3)]);
                        } else if matches!(self.nodes[a as usize], DagNode::App(..)) { self.tasks.extend([Add(ans.1), ApplyPairShift2(k, f_id, swapped, g), Ask(Op::Head(a))]); }
                        else { self.peel_repeat_lam(k, g, a, ans.1)?; }
                    } else if matches!(self.nodes[g as usize], DagNode::Lam(_)) { self.peel_repeat_lam(k, g, a, ans.1)?; }
                    else { let rep = self.intern_req(DagNode::Repeat(k, g))?; let (fused, extra) = self.fuse_app(rep, a)?; ans = (fused, ans.1.saturating_add(extra)); }
                }
                ApplyTetrate(base, k, g) => if let Some(res) = self.fold_tetrate(&base, &k, ans.0)? { ans = (res, ans.1.saturating_add(1)); } else { self.peel_repeat_lam(k, g, ans.0, ans.1)?; },
                ApplyPredRepeat(k, g) => if let Some(diff) = self.extract_church_sym_nat(ans.0).and_then(|n| n.sat_sub(&k)) { ans = (self.church_nat_dag(&diff)?, ans.1.saturating_add(1)); } else { self.peel_repeat_lam(k, g, ans.0, ans.1)?; },
                ApplyPairShift2(k, f_id, swapped, g) => if let Some((x, y)) = self.match_church_pair(ans.0) {
                    ans.0 = f_id;
                    self.tasks.extend([Add(ans.1.saturating_add(1)), BuildPairShift2(k, if swapped { x } else { y }, swapped), Unshift(3)]);
                } else { self.peel_repeat_lam(k, g, ans.0, ans.1)?; },
                FinishKleene(k1, a) => self.tasks.extend([BuildKleene(k1, ans.0), Ask(Op::Lift(a, 1, 0))]),
                BuildKleene(k1, fp) => {
                    let af = self.intern_req(DagNode::App(ans.0, fp))?;
                    let inner = self.apply_repeat_n(&k1, fp, af)?;
                    let v0 = self.intern_req(DagNode::Var(0))?;
                    let body = self.intern_req(DagNode::App(v0, inner))?;
                    ans.0 = self.intern_req(DagNode::Lam(body))?;
                }
                FinishPairShift1(k, a, swapped) => self.tasks.extend([BuildPairShift1(k, ans.0, swapped), Ask(Op::Lift(a, 1, 0))]),
                BuildPairShift1(k, fp, swapped) => ans.0 = self.build_pair_shift_curried(&k, fp, ans.0, swapped)?,
                BuildPairShift2(k, chosen, swapped) => ans.0 = self.build_pair_shift_cps(&k, ans.0, chosen, swapped)?,
                Unshift(rem) => if rem > 0 { let v0 = self.intern_req(DagNode::Var(0))?; self.tasks.extend([Unshift(rem - 1), Ask(Op::Sub(ans.0, v0, 0))]); },
                ExpandNat(nv) => { let (f, mut body) = (ans.0, self.intern_req(DagNode::Var(0))?); for _ in 0..nv { body = self.intern_req(DagNode::App(f, body))?; } ans.0 = self.intern_req(DagNode::Lam(body))?; }
                HeadOfResult => self.tasks.push(Ask(Op::Head(ans.0))),
                Strong => {
                    if self.meta[ans.0 as usize].normal { continue; }
                    self.tasks.push(Add(ans.1));
                    match self.nodes[ans.0 as usize].clone() {
                        DagNode::Lam(b) => self.tasks.extend([Abstract, Ask(Op::Normal(b))]),
                        DagNode::DropLam(k, b) if k.is_zero() => self.tasks.push(Ask(Op::Normal(b))),
                        DagNode::DropLam(k, b) => self.tasks.extend([WrapDropLam(k), Ask(Op::Normal(b))]),
                        DagNode::App(l, r) => self.tasks.extend([Pair(Op::Normal(r), true), Ask(Op::Normal(l))]),
                        DagNode::Repeat(k, _) if k.is_zero() => ans = (self.intern_identity()?, 1),
                        DagNode::Repeat(k, g) => self.tasks.extend([BuildRepeat(k), Ask(Op::Normal(g))]),
                        _ => return Err(DagStatus::ExpandLimit),
                    }
                }
                BuildRepeat(k) => if let Some(folded) = self.fold_repeat(&k, ans.0)? {
                    let steps = ans.1.saturating_add(1);
                    if self.meta[folded as usize].normal { ans = (folded, steps); }
                    else { self.tasks.extend([Add(steps), Ask(Op::Normal(folded))]); }
                } else if self.is_active_repeat_head(ans.0) {
                    if k.pred().is_none() { return Err(DagStatus::ExpandLimit); }
                    self.tasks.extend([Add(ans.1), Abstract, NormalizeRepeatVar0(k), Ask(Op::Lift(ans.0, 1, 0))]);
                } else { ans.0 = self.intern_req(DagNode::Repeat(k, ans.0))?; },
                NormalizeRepeatVar0(k) => {
                    let rep = self.intern_req(DagNode::Repeat(k, ans.0))?;
                    let v0 = self.intern_req(DagNode::Var(0))?;
                    let app = self.intern_req(DagNode::App(rep, v0))?;
                    self.tasks.push(Ask(Op::Normal(app)));
                }
                WrapRepeat(k) => ans.0 = self.intern_req(DagNode::Repeat(k, ans.0))?,
                WrapDropLam(k) => ans.0 = if let DagNode::DropLam(m, b2) = self.nodes[ans.0 as usize].clone() {
                    self.intern_req(DagNode::DropLam(k.add(&m), b2))?
                } else { self.intern_req(DagNode::DropLam(k, ans.0))? },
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
    use pimp_codec::{decode_eid_u64, encode_eid, Node, NodeKind};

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
    fn omega_cycle_soundness_and_persistent_arena_scrub() {
        let (w, mut dag) = (decode_eid_u64(6, 0).unwrap(), DagEngine::new(20_000, 64));
        let res = dag.normalize_expr(&app_e(w.clone(), w.clone()), 0);
        assert_eq!(res.status, DagStatus::Cycle);
        assert!(res.work < 30, "work={}", res.work);
        assert_eq!(dag.normalize_expr(&app_e(nat_e(3u32.into()), nat_e(2u32.into())), 0).sym_nat, Some(SymNat::from_u64(8)));

        // Soundness guard (applied AND bare Repeat(k, Lam)): MUST NOT return Normal!
        let bad = app_e(w, lam_e(1, app_e(var_e(0), app_e(nat_e(257u32.into()), var_e(0)))));
        assert!(matches!(dag.normalize_expr(&bad, 0).status, DagStatus::Cycle | DagStatus::WorkLimit));
        let g_div = lam_e(2, app_e(app_e(var_e(0), var_e(0)), app_e(var_e(1), var_e(1)))); // λa b. (a a) (b b)
        assert!(matches!(dag.normalize_expr(&app_e(nat_e(257u32.into()), g_div), 0).status, DagStatus::Cycle | DagStatus::WorkLimit));

        let e = lam_e(1, app_e(nat_e(5u32.into()), var_e(0)));
        dag.set_limits(20_000, 2);
        assert_eq!(dag.normalize_expr(&e, 0).expr, None);
        dag.set_limits(20_000, 16);
        assert!(dag.normalize_expr(&e, 0).expr.is_some());
    }

    #[test]
    fn church_add_mul_succ_pow_deep_and_pure_beta_const_lam() {
        let add = lam_e(4, app_e(app_e(var_e(0), var_e(2)), app_e(app_e(var_e(1), var_e(2)), var_e(3))));
        let mul = lam_e(3, app_e(var_e(0), app_e(var_e(1), var_e(2))));
        let succ = lam_e(3, app_e(var_e(1), app_e(app_e(var_e(0), var_e(1)), var_e(2))));
        let (a, mut dag) = (BigUint::from(10u32).pow(50), DagEngine::new(50_000, 64));
        let b = BigUint::from(3u32) * &a + 7u32;

        assert_eq!(dag.normalize_expr(&app_e(app_e(add, nat_e(a.clone())), nat_e(b.clone())), 0).sym_nat, Some(SymNat::from_biguint(&a + &b)));
        assert_eq!(dag.normalize_expr(&app_e(app_e(mul, nat_e(a.clone())), nat_e(b.clone())), 0).sym_nat, Some(SymNat::from_biguint(&a * &b)));
        assert_eq!(dag.normalize_expr(&app_e(succ, nat_e(a.clone())), 0).sym_nat, Some(SymNat::from_biguint(&a + 1u32)));
        assert_eq!(dag.normalize_expr(&app_e(nat_e(100_000u32.into()), nat_e(2u32.into())), 0).sym_nat.unwrap().modulo(7), 2);

        let deep_lam = Expr { nodes: vec![Node { k: 1_000, kind: NodeKind::Var(0) }] };
        assert_eq!(dag.normalize_expr(&deep_lam, 0).expr, Some(deep_lam));
        let r7 = dag.normalize_expr(&decode_eid_u64(7, 0).unwrap(), 0);
        assert_eq!((encode_eid(r7.expr.as_ref().unwrap(), 0).unwrap(), dag.eval_id_as_sym_nat(r7.root)), (BigUint::from(0u32), Some(SymNat::one())));
        let const_lam = lam_e(1, var_e(0));
        let rc = dag.normalize_expr(&app_e(nat_e(BigUint::from(10u32).pow(100)), const_lam.clone()), 1);
        assert_eq!((rc.status, rc.steps, rc.expr, dag.eval_id_as_sym_nat(rc.root)), (DagStatus::Normal, 1, Some(const_lam), None));
    }
}
