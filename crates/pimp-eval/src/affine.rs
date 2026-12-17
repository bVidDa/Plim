//! O(1) pure-beta affine progression accelerator for closed `eid-v1` (`context == 0`).
//!
//! Derives exact `(a, b)` progressions via `pimp_codec::encode_eid` on `F[0], F[1]` (asserting
//! `encode(F[2]) == a + 2 * b`), bucketed mod `216` in a `OnceLock` table. Pure-beta (ZERO eta!).
//! Zero floats (`0` floats). `wasm32`-clean.

use num_bigint::BigUint;
use num_traits::ToPrimitive;
use pimp_codec::{decode_eid_u64_fast, encode_eid, Expr, Node, NodeKind, GAMMA};
use std::sync::OnceLock;

const BUCKETS: usize = 216;
const MAX_HOPS: usize = 32;
/// Packed-lambda guards: smallest `q` with `k >= 7` at `d = 1` (`3^7`) and `k >= 6` at `d = 2` (`3^6`).
const LAM1_PACKED: (u64, u64) = (7_108, 2_187);
const LAM2_PACKED: (u64, u64) = (2_369, 729);

/// Outcome of an O(1) pure-beta affine progression lookup at `context == 0`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AffineOutcome {
    /// Direct native `Nat` normal form (`eid % 3 == 2`, `0` steps, Church-readable).
    DirectNat { nf_eid: u64 },
    /// Exact pure-beta normal form with step count and Church-readability flag.
    Normal { nf_eid: u64, steps: usize, church_readable: bool },
    /// Reduced in `steps` pure-beta steps to a smaller `target_eid` needing full evaluation.
    Redirect { target_eid: u64, steps: usize },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum RuleAction {
    ConstNormal { nf_eid: u64, steps: usize, church_readable: bool },
    SelfNormal { church_readable: bool },
    Redirect0 { steps: usize },
    RedirectLam1 { steps: usize },
    RedirectLam2 { steps: usize },
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct AffineRule { pub(crate) a: u64, pub(crate) b: u64, pub(crate) action: RuleAction }

enum StepResult {
    Normal { nf_eid: u64, steps: usize, church_readable: bool },
    Redirect { target_eid: u64, steps: usize },
}

struct AffineTable {
    offsets: [u16; BUCKETS + 1],
    rules: Vec<AffineRule>,
    raw: Vec<AffineRule>,
}

static TABLE: OnceLock<AffineTable> = OnceLock::new();

fn nd(k: u64, kind: NodeKind) -> Node { Node { k, kind } }
fn var(k: u64, v: u64) -> Expr { Expr { nodes: vec![nd(k, NodeKind::Var(v))] } }
fn nat(k: u64, c: u64) -> Expr { Expr { nodes: vec![nd(k, NodeKind::Nat(BigUint::from(c)))] } }
fn lam(k: u64, mut e: Expr) -> Expr { e.nodes[0].k += k; e }
fn app(l: Expr, r: Expr) -> Expr {
    let mut nodes = Vec::with_capacity(1 + l.nodes.len() + r.nodes.len());
    nodes.push(nd(0, NodeKind::App { right: 1 + l.nodes.len() }));
    for mut n in l.nodes { if let NodeKind::App { right } = &mut n.kind { *right += 1; } nodes.push(n); }
    let off = nodes.len();
    for mut n in r.nodes { if let NodeKind::App { right } = &mut n.kind { *right += off; } nodes.push(n); }
    Expr { nodes }
}
fn shift_closed(mut e: Expr, delta: u64) -> Expr {
    for n in &mut e.nodes { if let NodeKind::Var(v) = &mut n.kind { *v += delta; } }
    e
}
fn enc0(e: &Expr) -> u64 { encode_eid(e, 0).expect("valid closed expr").to_u64().expect("eid fits u64") }
fn gcd_u64(mut x: u64, mut y: u64) -> u64 { while y != 0 { let t = x % y; x = y; y = t; } x }

struct TableBuilder { raw: Vec<AffineRule> }

impl TableBuilder {
    fn new() -> Self { Self { raw: Vec::with_capacity(96) } }

    fn push(&mut self, a: u64, b: u64, action: RuleAction) {
        assert!(b > 0, "affine stride must be positive");
        self.raw.push(AffineRule { a, b, action });
    }

    fn add_hole<F: Fn(Expr) -> Expr>(&mut self, d_hole: u64, build: F, action: RuleAction) {
        let eval = |t: u64| enc0(&build(decode_eid_u64_fast(t, d_hole).expect("valid hole")));
        let (e0, e1) = (eval(0), eval(1));
        let b = e1.checked_sub(e0).expect("positive affine stride");
        assert_eq!(eval(2), e0 + 2 * b, "affine progression verification failed");
        self.push(e0, b, action);
    }

    fn add_nat_hole<F: Fn(u64) -> Expr>(&mut self, build: F, action: RuleAction) {
        let (e0, e1) = (enc0(&build(0)), enc0(&build(1)));
        let b = e1.checked_sub(e0).expect("positive nat-hole stride");
        assert_eq!(enc0(&build(2)), e0 + 2 * b, "nat-hole affine check failed");
        self.push(e0, b, action);
    }

    fn finish(self) -> AffineTable {
        let mut buckets: Vec<Vec<AffineRule>> = vec![Vec::new(); BUCKETS];
        let m = BUCKETS as u64;
        for rule in &self.raw {
            let g = gcd_u64(rule.b, m);
            for k in 0..(m / g) {
                buckets[((rule.a + k * g) % m) as usize].push(*rule);
            }
        }
        let (mut offsets, mut rules) = ([0u16; BUCKETS + 1], Vec::new());
        for (i, mut bucket) in buckets.into_iter().enumerate() {
            bucket.sort_by_key(|r| r.b);
            offsets[i] = u16::try_from(rules.len()).expect("bucket table fits u16");
            rules.extend(bucket);
        }
        offsets[BUCKETS] = u16::try_from(rules.len()).expect("bucket table fits u16");
        AffineTable { offsets, rules, raw: self.raw }
    }
}

fn build_table() -> AffineTable {
    let mut tb = TableBuilder::new();
    let (id, k_comb, zero_ch) = (var(1, 0), var(2, 0), var(2, 1));
    let (m_comb, lam_zero) = (lam(1, app(var(0, 0), var(0, 0))), nat(1, 0));
    let (nf_id, nf_zero, nf_k, nf_0ch) = (enc0(&id), enc0(&nat(0, 0)), enc0(&k_comb), enc0(&zero_ch));
    let (nf_lam0, nf_lam2_0, nf_lam3_v2, nf_lam4_v3) = (enc0(&lam_zero), enc0(&nat(2, 0)), enc0(&var(3, 2)), enc0(&var(4, 3)));
    let cn = |nf_eid, steps, church_readable| RuleAction::ConstNormal { nf_eid, steps, church_readable };

    // Depth 0: single application L T (pure-beta, ZERO Nat(n>=1) T!)
    tb.add_hole(0, |t| app(nat(0, 0), t), cn(nf_id, 1, true));
    tb.add_hole(0, |t| app(id.clone(), t), RuleAction::Redirect0 { steps: 1 });
    tb.add_hole(0, |t| app(lam(1, app(nat(0, 0), var(0, 0))), t), cn(nf_id, 2, true));
    tb.add_hole(0, |t| app(lam(1, app(var(1, 1), var(0, 0))), t), RuleAction::Redirect0 { steps: 2 });

    // Constant lambda (λv0. C) T -> C (1 step, closed normal-form C)
    let const_targets: &[(Expr, bool)] = &[
        (nat(0, 0), true), (nat(0, 1), true), (nat(0, 2), true), (nat(0, 3), true),
        (nat(0, 4), true), (nat(0, 5), true), (nat(0, 6), true), (id.clone(), true),
        (k_comb.clone(), false), (zero_ch.clone(), true), (m_comb.clone(), false),
        (nat(1, 0), false), (nat(1, 1), false), (nat(1, 2), false),
    ];
    for (c_expr, church) in const_targets {
        let (nf_eid, lifted) = (enc0(c_expr), lam(1, shift_closed(c_expr.clone(), 1)));
        tb.add_hole(0, |t| app(lifted.clone(), t), cn(nf_eid, 1, *church));
    }

    // Depth 0: double/triple application (L1 L2) T
    tb.add_hole(0, |t| app(app(id.clone(), id.clone()), t), RuleAction::Redirect0 { steps: 2 });
    tb.add_hole(0, |t| app(app(id.clone(), nat(0, 0)), t), cn(nf_id, 2, true));
    tb.add_hole(0, |t| app(app(id.clone(), lam_zero.clone()), t), cn(nf_zero, 2, true));
    tb.add_hole(0, |t| app(app(id.clone(), zero_ch.clone()), t), cn(nf_id, 2, true));

    let small_args = [nat(0, 0), id.clone(), nat(0, 1), nat(0, 2), lam_zero.clone(), k_comb.clone(), zero_ch.clone()];
    for a in &small_args {
        tb.add_hole(0, |t| app(app(nat(0, 0), a.clone()), t), RuleAction::Redirect0 { steps: 2 });
    }
    for a in &small_args[..4] {
        tb.add_hole(0, |t| app(app(lam_zero.clone(), a.clone()), t), cn(nf_id, 2, true));
        tb.add_hole(0, |t| app(app(zero_ch.clone(), a.clone()), t), RuleAction::Redirect0 { steps: 2 });
    }
    for a in &small_args[..2] {
        tb.add_hole(0, |t| app(app(nat(2, 0), a.clone()), t), cn(nf_zero, 2, true));
    }
    for n in [1u64, 2] {
        tb.add_hole(0, |t| app(app(nat(0, n), nat(0, 0)), t), cn(nf_id, 2, true));
        tb.add_hole(0, |t| app(app(nat(0, n), id.clone()), t), RuleAction::Redirect0 { steps: 2 });
        tb.add_hole(0, |t| app(app(nat(0, n), lam_zero.clone()), t), cn(nf_zero, 2, true));
    }

    // (K A) T -> A for small normal-form A (EID 0, 2, 3, 5, 6, 8, 9, 12) + ((I K) A) T -> A
    let k_vals: &[(Expr, bool)] = &[
        (id.clone(), true), (nat(0, 0), true), (k_comb.clone(), false), (nat(0, 1), true),
        (m_comb.clone(), false), (nat(0, 2), true), (lam_zero.clone(), false), (zero_ch.clone(), true),
    ];
    for (a_expr, church) in k_vals {
        tb.add_hole(0, |t| app(app(k_comb.clone(), a_expr.clone()), t), cn(enc0(a_expr), 2, *church));
    }
    for (a_expr, church) in &k_vals[..2] {
        tb.add_hole(0, |t| app(app(app(id.clone(), k_comb.clone()), a_expr.clone()), t), cn(enc0(a_expr), 3, *church));
    }

    // Depth 1: λv0. (...) (hole at d = 1)
    tb.add_hole(1, |t| lam(1, app(nat(0, 0), t)), cn(nf_0ch, 1, true));
    tb.add_hole(1, |t| lam(1, app(var(1, 1), t)), RuleAction::RedirectLam1 { steps: 1 });
    tb.add_hole(1, |t| lam(1, app(var(1, 0), t)), cn(nf_id, 1, true));
    tb.add_hole(1, |t| lam(1, app(nat(1, 0), t)), cn(nf_lam0, 1, false));
    tb.add_hole(1, |t| lam(1, app(nat(1, 1), t)), cn(enc0(&nat(1, 1)), 1, false));
    tb.add_hole(1, |t| lam(1, app(nat(1, 2), t)), cn(enc0(&nat(1, 2)), 1, false));
    tb.add_hole(1, |t| lam(1, app(var(2, 0), t)), cn(nf_k, 1, false));
    tb.add_hole(1, |t| lam(1, app(var(2, 2), t)), cn(nf_0ch, 1, true));
    tb.add_hole(1, |t| lam(1, app(nat(2, 0), t)), cn(nf_lam2_0, 1, false));
    tb.add_hole(1, |t| lam(1, app(app(nat(0, 0), var(0, 0)), t)), RuleAction::RedirectLam1 { steps: 2 });
    tb.add_hole(1, |t| lam(1, app(app(nat(0, 0), nat(0, 0)), t)), RuleAction::RedirectLam1 { steps: 2 });
    tb.add_hole(1, |t| lam(1, app(app(var(1, 1), nat(0, 0)), t)), cn(nf_0ch, 2, true));

    // Depth 2 & 3: λv0. λv1. (...) and λv0. λv1. λv2. (...)
    tb.add_hole(2, |t| lam(2, app(nat(0, 0), t)), cn(nf_lam3_v2, 1, false));
    tb.add_hole(2, |t| lam(2, app(var(1, 2), t)), RuleAction::RedirectLam2 { steps: 1 });
    tb.add_hole(2, |t| lam(2, app(var(1, 0), t)), cn(nf_k, 1, false));
    tb.add_hole(2, |t| lam(2, app(var(1, 1), t)), cn(nf_0ch, 1, true));
    tb.add_hole(2, |t| lam(2, app(nat(1, 0), t)), cn(nf_lam2_0, 1, false));
    tb.add_hole(3, |t| lam(3, app(nat(0, 0), t)), cn(nf_lam4_v3, 1, false));

    // Neutral-head SelfNormal progressions ending in rightmost Nat(c) (0 steps, non-Church)
    let sn = RuleAction::SelfNormal { church_readable: false };
    tb.add_nat_hole(|c| lam(1, app(var(0, 0), nat(0, c))), sn);
    tb.add_nat_hole(|c| lam(1, app(var(0, 0), nat(1, c))), sn);
    tb.add_nat_hole(|c| lam(1, app(var(0, 0), nat(2, c))), sn);
    tb.add_nat_hole(|c| lam(1, app(var(0, 0), app(var(0, 0), nat(0, c)))), sn);
    tb.add_nat_hole(|c| lam(1, app(app(var(0, 0), var(0, 0)), nat(0, c))), sn);
    tb.add_nat_hole(|c| lam(1, app(app(var(0, 0), nat(0, 0)), nat(0, c))), sn);
    for v in [0u64, 1] {
        tb.add_nat_hole(|c| lam(2, app(var(0, v), nat(0, c))), sn);
        tb.add_nat_hole(|c| lam(2, app(var(0, v), nat(1, c))), sn);
    }
    for v in [0u64, 1, 2] { tb.add_nat_hole(|c| lam(3, app(var(0, v), nat(0, c))), sn); }
    tb.finish()
}

fn affine_table() -> &'static AffineTable { TABLE.get_or_init(build_table) }

impl AffineTable {
    #[inline]
    fn lookup(&self, cur: u64) -> Option<StepResult> {
        let b = (cur % BUCKETS as u64) as usize;
        let slice = &self.rules[usize::from(self.offsets[b])..usize::from(self.offsets[b + 1])];
        for rule in slice {
            if cur < rule.a { continue; }
            let diff = cur - rule.a;
            if !diff.is_multiple_of(rule.b) { continue; }
            let q = diff / rule.b;
            return match rule.action {
                RuleAction::ConstNormal { nf_eid, steps, church_readable } => {
                    Some(StepResult::Normal { nf_eid, steps, church_readable })
                }
                RuleAction::SelfNormal { church_readable } => {
                    Some(StepResult::Normal { nf_eid: cur, steps: 0, church_readable })
                }
                RuleAction::Redirect0 { steps } => Some(StepResult::Redirect { target_eid: q, steps }),
                RuleAction::RedirectLam1 { steps } => {
                    let packed = q >= LAM1_PACKED.0 && (q - LAM1_PACKED.0).is_multiple_of(LAM1_PACKED.1);
                    (!packed).then(|| q.checked_mul(3)).flatten().map(|target_eid| StepResult::Redirect { target_eid, steps })
                }
                RuleAction::RedirectLam2 { steps } => {
                    let packed = q >= LAM2_PACKED.0 && (q - LAM2_PACKED.0).is_multiple_of(LAM2_PACKED.1);
                    (!packed).then(|| q.checked_mul(9).and_then(|v| v.checked_add(3))).flatten()
                        .map(|target_eid| StepResult::Redirect { target_eid, steps })
                }
            };
        }
        None
    }
}

/// Fast O(1) check for single-node pure lambda normal forms `λ^k. Var(v)` and `λ^k. Nat(c)` (`1 <= k <= 7`).
#[inline]
pub(crate) fn check_pure_lam_leaf(eid: u64) -> Option<bool> {
    let mut n = eid / 3;
    for d in 1u64..8 {
        if n < d { return Some((d == 1 && n == 0) || (d == 2 && n == 1)); }
        let diff = n - d;
        match diff % 3 { 2 => return Some(false), 1 => return None, _ => n = diff / 3 }
    }
    None
}

pub(crate) fn raw_rules() -> &'static [AffineRule] { &affine_table().raw }

#[inline]
fn apply_aff(a: &mut u128, b: &mut u128, mul: u128, add: u128) -> Option<()> {
    *a = a.checked_mul(mul)?.checked_add(add)?;
    *b = b.checked_mul(mul)?;
    (*a <= u128::from(u64::MAX) && *b <= u128::from(u64::MAX)).then_some(())
}

#[inline]
fn gamma_aff(val: u64) -> Option<(u128, u128)> {
    if val == 0 { return Some((2, 0)); }
    let block = u128::from(val) + 1;
    let z = 127 - block.leading_zeros();
    let shift = 2 * z + 1;
    if shift >= 64 { return None; }
    let pow_z = 1u128 << z;
    Some((1u128 << shift, (pow_z | ((block - pow_z) << (z + 1))) - 1))
}

/// Symbolic linear form `(a, b, d_cut)` for `expr` with tail-cut `cut`:
/// replacing `expr.nodes[cut..]` by any subtree `X` of EID `q` at depth `d_cut` yields `a + b * q`.
pub(crate) fn prefix_linear_u64(expr: &Expr, cut: usize) -> Option<(u64, u64, u64)> {
    if cut > expr.nodes.len() { return None; }
    let (mut meta, mut pending, mut d) = (Vec::with_capacity(cut), Vec::new(), 0u64);
    for (idx, node) in expr.nodes[..cut].iter().enumerate() {
        meta.push((d, pending.is_empty()));
        match node.kind {
            NodeKind::App { right } => { d = d.checked_add(node.k)?; pending.push((right, d)); }
            NodeKind::Var(_) | NodeKind::Nat(_) => {
                let (exp_r, pd) = pending.pop()?;
                if exp_r != idx + 1 { return None; }
                d = pd;
            }
        }
    }
    if !pending.is_empty() { return None; }
    let (d_cut, mut a, mut b) = (d, 0u128, 1u128);
    for (node, (d_start, last)) in expr.nodes[..cut].iter().rev().zip(meta.into_iter().rev()) {
        let (k, d_inner) = (node.k, d_start.checked_add(node.k)?);
        let packed = k >= GAMMA;
        if last {
            if !matches!(node.kind, NodeKind::App { .. }) { return None; }
            apply_aff(&mut a, &mut b, if packed { 2 } else { 3 }, u128::from(d_inner) + u128::from(!packed))?;
        } else {
            let base = u128::from(d_inner) + if packed { 2 } else { 3 };
            match &node.kind {
                NodeKind::Var(v) if *v < d_inner => apply_aff(&mut a, &mut b, base, u128::from(*v))?,
                NodeKind::Var(_) => return None,
                NodeKind::App { .. } => apply_aff(&mut a, &mut b, base, u128::from(d_inner) + u128::from(!packed))?,
                NodeKind::Nat(c) => {
                    let (gm, ga) = gamma_aff(c.to_u64()?)?;
                    apply_aff(&mut a, &mut b, gm, ga)?;
                    apply_aff(&mut a, &mut b, base, u128::from(d_inner) + if packed { 1 } else { 2 })?;
                }
            }
        }
        if packed { let (gm, ga) = gamma_aff(k - GAMMA)?; apply_aff(&mut a, &mut b, gm, ga)?; }
        for off in (0..k.min(GAMMA)).rev() {
            let dp = u128::from(d_start + off);
            apply_aff(&mut a, &mut b, if last { 3 } else { dp + 3 }, dp)?;
        }
    }
    Some((a as u64, b as u64, d_cut))
}

/// Symbolic linear form `(a, b)` for `expr` ending in a trailing `Nat(q)` leaf: `EID(q) = a + b * q`.
pub(crate) fn prefix_nat_tail_u64(expr: &Expr) -> Option<(u64, u64)> {
    let last_idx = expr.nodes.len().checked_sub(1)?;
    let (pa, pb, d_cut) = prefix_linear_u64(expr, last_idx)?;
    let (k, d_inner) = (expr.nodes[last_idx].k, d_cut.checked_add(expr.nodes[last_idx].k)?);
    let (mut la, mut lb) = (0u128, 1u128);
    if k >= GAMMA {
        apply_aff(&mut la, &mut lb, 2, u128::from(d_inner) + 1)?;
        let (gm, ga) = gamma_aff(k - GAMMA)?;
        apply_aff(&mut la, &mut lb, gm, ga)?;
    } else {
        apply_aff(&mut la, &mut lb, 3, u128::from(d_inner) + 2)?;
    }
    for off in (0..k.min(GAMMA)).rev() { apply_aff(&mut la, &mut lb, 3, u128::from(d_cut + off))?; }
    let a = u128::from(pa).checked_add(u128::from(pb).checked_mul(la)?)?;
    let b = u128::from(pb).checked_mul(lb)?;
    Some((u64::try_from(a).ok()?, u64::try_from(b).ok()?))
}

#[inline]
pub(crate) fn has_any_redex(expr: &Expr) -> bool {
    expr.nodes.iter().enumerate().any(|(i, n)| {
        matches!(n.kind, NodeKind::App { .. })
            && expr.nodes.get(i + 1).is_some_and(|l| l.k > 0 || matches!(l.kind, NodeKind::Nat(_)))
    })
}

pub(crate) fn shift_body_nodes(slice: &[Node], app_k: u64, d_cut: u64, out: &mut Vec<Node>) {
    for (j, n) in slice.iter().enumerate() {
        let k = if j == 0 { n.k - 1 + app_k } else { n.k };
        let kind = match &n.kind {
            NodeKind::App { right: r } => NodeKind::App { right: r - 1 },
            NodeKind::Var(v) if *v > d_cut => NodeKind::Var(v - 1),
            other => other.clone(),
        };
        out.push(Node { k, kind });
    }
}

/// Total number of verified pure-beta affine progression rules (table rules + `Nat` / `λ^{1..=7}. Nat` lanes).
#[must_use]
pub fn rule_count() -> usize { affine_table().raw.len() + 8 }

/// Resolve a closed `eid-v1` (`context == 0`) in O(1) via verified pure-beta affine progressions,
/// chasing redirects up to `32` hops.
#[must_use]
pub fn resolve_affine_u64(eid: u64) -> Option<AffineOutcome> {
    let table = affine_table();
    let (mut cur, mut total_steps) = (eid, 0usize);
    for _ in 0..MAX_HOPS {
        let rem3 = cur % 3;
        if rem3 == 2 {
            return Some(if total_steps == 0 {
                AffineOutcome::DirectNat { nf_eid: cur }
            } else {
                AffineOutcome::Normal { nf_eid: cur, steps: total_steps, church_readable: true }
            });
        }
        if rem3 == 0 {
            if let Some(church_readable) = check_pure_lam_leaf(cur) {
                return Some(AffineOutcome::Normal { nf_eid: cur, steps: total_steps, church_readable });
            }
        }
        let Some(step) = table.lookup(cur) else { break };
        match step {
            StepResult::Normal { nf_eid, steps, church_readable } => {
                return Some(AffineOutcome::Normal { nf_eid, steps: total_steps.saturating_add(steps), church_readable });
            }
            StepResult::Redirect { target_eid, steps } => {
                cur = target_eid;
                total_steps = total_steps.saturating_add(steps);
            }
        }
    }
    (total_steps > 0).then_some(AffineOutcome::Redirect { target_eid: cur, steps: total_steps })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::eval::{eval_as_nat, eval_eid, EvalBudget, EvalStatus};

    #[test]
    fn affine_rules_exhaustive_soundness_and_hit_rate() {
        let budget = EvalBudget::default();
        assert!(rule_count() >= 50);

        for eid in 0u64..20_000 {
            let Some(out) = resolve_affine_u64(eid) else { continue };
            let res = eval_eid(&BigUint::from(eid), 0, budget).unwrap();
            match out {
                AffineOutcome::DirectNat { nf_eid } => {
                    assert_eq!((res.status, res.steps, nf_eid), (EvalStatus::NormalForm, 0, eid));
                    assert_eq!(encode_eid(&res.term.to_expr(0).unwrap(), 0).unwrap(), BigUint::from(nf_eid));
                    assert!(eval_as_nat(&res.term, budget).is_some());
                }
                AffineOutcome::Normal { nf_eid, church_readable, .. } => {
                    assert_eq!(res.status, EvalStatus::NormalForm, "eid={eid}");
                    assert_eq!(encode_eid(&res.term.to_expr(0).unwrap(), 0).unwrap(), BigUint::from(nf_eid), "eid={eid}");
                    assert_eq!(eval_as_nat(&res.term, budget).is_some(), church_readable, "church eid={eid}");
                }
                AffineOutcome::Redirect { target_eid, steps } => {
                    assert!(steps > 0, "eid={eid}");
                    let tres = eval_eid(&BigUint::from(target_eid), 0, budget).unwrap();
                    assert_eq!(res.status, tres.status, "eid={eid} -> {target_eid}");
                    if res.status == EvalStatus::NormalForm { assert_eq!(res.term, tres.term, "eid={eid}"); }
                }
            }
        }

        for q in [LAM1_PACKED.0, LAM1_PACKED.0 + LAM1_PACKED.1] {
            let eid = enc0(&lam(1, app(var(1, 1), decode_eid_u64_fast(q, 1).unwrap())));
            assert_eq!(resolve_affine_u64(eid), None);
        }
        for q in [LAM2_PACKED.0, LAM2_PACKED.0 + LAM2_PACKED.1] {
            let eid = enc0(&lam(2, app(var(1, 2), decode_eid_u64_fast(q, 2).unwrap())));
            assert_eq!(resolve_affine_u64(eid), None);
        }
        // Zero-eta check: Nat(1) M must NOT redirect.
        assert_eq!(resolve_affine_u64(enc0(&app(nat(0, 1), lam(1, app(var(0, 0), var(0, 0)))))), None);

        let hits = (0u64..100_000).filter(|&e| resolve_affine_u64(e).is_some()).count();
        assert!(hits > 60_000, "expected >60% hit rate on 0..100_000, got {hits}/100000");
    }
}
