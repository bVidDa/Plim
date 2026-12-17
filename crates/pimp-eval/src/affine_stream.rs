//! Push-sieve structural affine engine & zero-alloc streaming `u64` fast path (`context == 0`).
//!
//! Auto-derives exception-free 1-step `eid-v1` structural rules `(a, b, c, e)` via symbolic linear
//! forms over `0..10_000`, projects contiguous `16_384`-EID blocks with pure-addition inner loops,
//! and resolves closed `u64` EIDs in zero-alloc streaming passes with 64-hop chasing + 64k seed.
//! Pure-beta (ZERO eta!). Zero floating-point arithmetic (`0` floats). `wasm32`-clean.

use crate::affine::{
    has_any_redex, prefix_linear_u64, prefix_nat_tail_u64, raw_rules, resolve_affine_u64,
    shift_body_nodes, AffineOutcome, RuleAction,
};
use crate::eval::EvalBudget;
use crate::session::is_pure_church_readable;
use num_traits::Zero;
use pimp_codec::{decode_eid_u64_fast, encode_eid_u64, gamma_decode_u64, Expr, Node, NodeKind, GAMMA};
use rustc_hash::FxHashMap;
use std::sync::OnceLock;

/// Push-sieve chunk size (16,384 EIDs = 192 KiB L2-resident reusable buffer per worker).
pub(crate) const SIEVE_CHUNK_SIZE: usize = 16_384;
/// Lazy 64k seed table size (`65_536 * 16 B = 1 MiB`) & min count threshold (`4_096`).
pub(crate) const SEED_LEN: usize = 65_536;
pub(crate) const SEED_MIN_COUNT: u64 = 4_096;

const AUTO_SCAN_LIMIT: u64 = 10_000;
const MAX_AUTO_STRIDE: u64 = 1 << 24;
const MAX_CHASE_HOPS: usize = 64;
const MAX_STREAM_NODES: usize = 64;
const TAG_UNSET: u32 = 0;
const TAG_NORMAL: u32 = 1;
const TAG_REDIRECT: u32 = 2;
const CHURCH_BIT: u32 = 4;
const TAG_MASK: u32 = 3;

#[inline]
const fn pack_meta(tag: u32, church: bool, steps: usize) -> u32 {
    tag | if church { CHURCH_BIT } else { 0 } | ((if steps > 0x0FFF_FFFF { 0x0FFF_FFFF } else { steps as u32 }) << 3)
}

#[derive(Clone, Copy, Debug)]
struct SieveRule { a: u64, b: u64, c: u64, e: u64, meta: u32, is_self: bool }
struct SieveTable { dense: Vec<SieveRule>, sparse: Vec<SieveRule> }

/// Reusable per-worker push-sieve buffer (`SIEVE_CHUNK_SIZE` slots).
pub(crate) struct SieveBuf { pub(crate) vals: Vec<u64>, pub(crate) meta: Vec<u32> }
impl Default for SieveBuf {
    fn default() -> Self { Self { vals: vec![0u64; SIEVE_CHUNK_SIZE], meta: vec![0u32; SIEVE_CHUNK_SIZE] } }
}

/// Compact `<= 16`-byte entry in the lazy `65_536`-entry closed `EID` seed table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub(crate) enum SeedKind { NormalU64 = 0, NormalNoU64 = 1, Cycle = 2, NonTerminating = 3, Fallback = 4 }

#[derive(Clone, Copy, Debug)]
pub(crate) struct SeedEntry {
    pub(crate) val: u64, pub(crate) steps: u32, pub(crate) kind: SeedKind, pub(crate) flags: u8, pub(crate) _pad: u16,
}

/// Resolution outcome from the push-sieve + streaming `u64` + 64k seed pipeline.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum StreamOutcome {
    DirectNat { nf_eid: u64 },
    NormalU64 { nf_eid: u64, steps: usize, church_readable: bool },
    SeedNormalNoU64 { steps: usize, direct_nat: bool, church_readable: bool },
    Cycle { steps: usize },
    NonTerminating { steps: usize },
    Fallback { target_eid: u64, steps: usize },
}

static SIEVE_TABLE: OnceLock<SieveTable> = OnceLock::new();

#[inline]
pub(crate) fn seed_budget_ok(b: EvalBudget) -> bool {
    b.max_nodes >= 8_192 && b.max_depth >= 512 && b.max_nat_expand >= 256 && b.max_steps >= 64 && b.max_pow_bits >= 16_384
}

// Auto-derived 1-step structural rules & push-sieve projection

fn build_sieve_table() -> SieveTable {
    let mut map: FxHashMap<(u64, u64), SieveRule> = FxHashMap::default();
    let mut insert = |r: SieveRule| {
        if r.b == 0 || r.b > MAX_AUTO_STRIDE { return; }
        map.entry((r.a, r.b)).and_modify(|old| {
            let (on, nn) = ((old.meta & TAG_MASK) == TAG_NORMAL, (r.meta & TAG_MASK) == TAG_NORMAL);
            if (!on && nn) || (on == nn && (r.meta >> 3) > (old.meta >> 3)) { *old = r; }
        }).or_insert(r);
    };

    for rule in raw_rules() {
        let r = match rule.action {
            RuleAction::ConstNormal { nf_eid, steps, church_readable } => SieveRule { a: rule.a, b: rule.b, c: nf_eid, e: 0, meta: pack_meta(TAG_NORMAL, church_readable, steps), is_self: false },
            RuleAction::SelfNormal { church_readable } => SieveRule { a: rule.a, b: rule.b, c: rule.a, e: rule.b, meta: pack_meta(TAG_NORMAL, church_readable, 0), is_self: true },
            RuleAction::Redirect0 { steps } => SieveRule { a: rule.a, b: rule.b, c: 0, e: 1, meta: pack_meta(TAG_REDIRECT, false, steps), is_self: false },
            RuleAction::RedirectLam1 { .. } | RuleAction::RedirectLam2 { .. } => continue,
        };
        insert(r);
    }

    let (mut d_start, mut pend) = (Vec::with_capacity(32), Vec::with_capacity(16));
    for eid in 0..AUTO_SCAN_LIMIT {
        if eid % 3 == 2 { continue; }
        let Ok(expr) = decode_eid_u64_fast(eid, 0) else { continue };
        let len = expr.nodes.len();
        d_start.clear(); pend.clear();
        let (mut d, mut first_redex) = (0u64, None);
        for (i, n) in expr.nodes.iter().enumerate() {
            d_start.push(d);
            match n.kind {
                NodeKind::App { right } => {
                    if first_redex.is_none() && expr.nodes.get(i + 1).is_some_and(|l| l.k > 0 || matches!(l.kind, NodeKind::Nat(_))) {
                        first_redex = Some((i, right));
                    }
                    d += n.k; pend.push(d);
                }
                NodeKind::Var(_) | NodeKind::Nat(_) => if let Some(pd) = pend.pop() { d = pd; },
            }
        }
        let Some((app_idx, right)) = first_redex else {
            if len >= 2 && matches!(&expr.nodes[len - 1].kind, NodeKind::Nat(c) if c.is_zero()) {
                if let Some((a, b)) = prefix_nat_tail_u64(&expr).filter(|&(a, _)| a == eid) {
                    insert(SieveRule { a, b, c: a, e: b, meta: pack_meta(TAG_NORMAL, false, 0), is_self: true });
                }
            }
            continue;
        };
        let Some((a, b, d_cut)) = prefix_linear_u64(&expr, right).filter(|&(a, _, _)| a == eid) else { continue };
        let (app_k, l_node) = (expr.nodes[app_idx].k, &expr.nodes[app_idx + 1]);

        if l_node.k == 0 && matches!(&l_node.kind, NodeKind::Nat(c) if c.is_zero()) {
            let mut nodes = expr.nodes[..app_idx].to_vec();
            nodes.push(Node { k: app_k + 1, kind: NodeKind::Var(d_cut) });
            let target = Expr { nodes };
            if let Some(c) = encode_eid_u64(&target, 0) {
                let is_norm = !has_any_redex(&target);
                insert(SieveRule { a, b, c, e: 0, meta: pack_meta(if is_norm { TAG_NORMAL } else { TAG_REDIRECT }, is_norm && is_pure_church_readable(&target, 0), 1), is_self: false });
            }
            continue;
        }
        if l_node.k == 0 { continue; }

        let (mut occ_cnt, mut occ_idx, mut occ_d) = (0usize, 0usize, 0u64);
        for i in (app_idx + 1)..right {
            if expr.nodes[i].kind == NodeKind::Var(d_cut) { (occ_cnt, occ_idx, occ_d) = (occ_cnt + 1, i, d_start[i] + expr.nodes[i].k); }
        }
        if occ_cnt == 0 {
            let mut nodes = expr.nodes[..app_idx].to_vec();
            shift_body_nodes(&expr.nodes[(app_idx + 1)..right], app_k, d_cut, &mut nodes);
            let target = Expr { nodes };
            if let Some(c) = encode_eid_u64(&target, 0) {
                let is_norm = !has_any_redex(&target);
                let church = is_norm && (matches!(&target.nodes[0].kind, NodeKind::Nat(_) if target.nodes.len() == 1 && target.nodes[0].k == 0) || is_pure_church_readable(&target, 0));
                insert(SieveRule { a, b, c, e: 0, meta: pack_meta(if is_norm { TAG_NORMAL } else { TAG_REDIRECT }, church, 1), is_self: false });
            }
        } else if occ_cnt == 1 && occ_idx == right - 1 && expr.nodes[occ_idx].k == 0 && occ_d == d_cut + 1 {
            let (l_len, dest_cut) = (right - (app_idx + 1), app_idx + right - (app_idx + 1) - 1);
            if (dest_cut == 0 && d_cut > 0) || (l_len == 1 && app_k > 0) { continue; }
            let mut nodes = expr.nodes[..app_idx].to_vec();
            shift_body_nodes(&expr.nodes[(app_idx + 1)..(right - 1)], app_k, d_cut, &mut nodes);
            nodes.extend(decode_eid_u64_fast(0, d_cut).expect("valid dummy").nodes);
            if let Some((c, e, dest_d)) = prefix_linear_u64(&Expr { nodes }, dest_cut) {
                if dest_d == d_cut && e < b { insert(SieveRule { a, b, c, e, meta: pack_meta(TAG_REDIRECT, false, 1), is_self: false }); }
            }
        }
    }

    let (mut dense, mut sparse): (Vec<_>, Vec<_>) = map.into_values().partition(|r| r.b < SIEVE_CHUNK_SIZE as u64);
    dense.sort_by_key(|r| (u8::from((r.meta & TAG_MASK) != TAG_NORMAL), r.b, r.a));
    sparse.sort_by_key(|r| (r.a, r.b));
    SieveTable { dense, sparse }
}

pub(crate) fn warm_sieve_table() { let _ = SIEVE_TABLE.get_or_init(build_sieve_table); }

#[inline]
fn first_hit(a: u64, b: u64, lo: u64, hi: u64) -> Option<(u64, usize)> {
    if a >= lo { return (a < hi).then(|| (0u64, (a - lo) as usize)); }
    let q0 = (lo - a).div_ceil(b);
    let first = q0.checked_mul(b)?.checked_add(a)?;
    (first < hi).then(|| (q0, (first - lo) as usize))
}

/// Push-sieve `[lo, lo + len)` into `buf` (`len <= SIEVE_CHUNK_SIZE`) via pure-addition inner loops.
pub(crate) fn project_block_u64(lo: u64, len: usize, buf: &mut SieveBuf) {
    debug_assert!(len <= SIEVE_CHUNK_SIZE);
    let table = SIEVE_TABLE.get_or_init(build_sieve_table);
    let (meta, vals, hi) = (&mut buf.meta[..len], &mut buf.vals[..len], lo.saturating_add(len as u64));
    meta.fill(TAG_UNSET);

    for r in &table.dense {
        let Some((q0, mut i)) = first_hit(r.a, r.b, lo, hi) else { continue };
        let step = r.b as usize;
        if r.is_self {
            let mut y = lo + i as u64;
            while i < len { if meta[i] == TAG_UNSET { vals[i] = y; meta[i] = r.meta; } i += step; y = y.wrapping_add(r.b); }
        } else if r.e == 0 {
            while i < len { if meta[i] == TAG_UNSET { vals[i] = r.c; meta[i] = r.meta; } i += step; }
        } else {
            let Some(mut y) = q0.checked_mul(r.e).and_then(|p| r.c.checked_add(p)) else { continue };
            if (((len - 1 - i) / step) as u64).checked_mul(r.e).and_then(|p| y.checked_add(p)).is_none() { continue; }
            while i < len { if meta[i] == TAG_UNSET { vals[i] = y; meta[i] = r.meta; } i += step; y += r.e; }
        }
    }
    for r in &table.sparse {
        if r.a >= hi { break; }
        let Some((q0, i)) = first_hit(r.a, r.b, lo, hi) else { continue };
        if meta[i] != TAG_UNSET { continue; }
        let val = if r.is_self { lo + i as u64 } else if r.e == 0 { r.c }
            else { let Some(v) = q0.checked_mul(r.e).and_then(|p| r.c.checked_add(p)) else { continue }; v };
        vals[i] = val; meta[i] = r.meta;
    }
}

// Zero-alloc streaming u64 compositional fast path + 64-hop chase

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum HeadKind { Var(u64), App, Nat(u64) }
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Head { k: u64, kind: HeadKind }

fn decode_head(n: &mut u64, mut d: u64, more: bool) -> Option<Head> {
    for k in 0..GAMMA {
        if more {
            let (d128, base, n128) = (u128::from(d), u128::from(d) + 3, u128::from(*n));
            let (q, r) = ((n128 / base) as u64, n128 % base);
            if r < d128 { *n = q; return Some(Head { k, kind: HeadKind::Var(r as u64) }); }
            if r == d128 { *n = q; d = d.checked_add(1)?; continue; }
            if r == d128 + 1 { *n = q; return Some(Head { k, kind: HeadKind::App }); }
            let (c, h) = gamma_decode_u64(q); *n = h; return Some(Head { k, kind: HeadKind::Nat(c) });
        }
        if *n < d { let v = *n; *n = 0; return Some(Head { k, kind: HeadKind::Var(v) }); }
        let (q, r) = ((*n - d) / 3, (*n - d) % 3);
        if r == 0 { *n = q; d = d.checked_add(1)?; continue; }
        if r == 1 { *n = q; return Some(Head { k, kind: HeadKind::App }); }
        *n = 0; return Some(Head { k, kind: HeadKind::Nat(q) });
    }
    let (extra, h) = gamma_decode_u64(*n);
    let (kt, di) = (GAMMA.checked_add(extra)?, d.checked_add(extra)?);
    if more {
        let (d128, base, h128) = (u128::from(di), u128::from(di) + 2, u128::from(h));
        let (q, r) = ((h128 / base) as u64, h128 % base);
        if r < d128 { *n = q; return Some(Head { k: kt, kind: HeadKind::Var(r as u64) }); }
        if r == d128 { *n = q; return Some(Head { k: kt, kind: HeadKind::App }); }
        let (c, h2) = gamma_decode_u64(q); *n = h2; Some(Head { k: kt, kind: HeadKind::Nat(c) })
    } else if h < di { *n = 0; Some(Head { k: kt, kind: HeadKind::Var(h) }) }
    else if ((h - di) & 1) == 0 { *n = (h - di) >> 1; Some(Head { k: kt, kind: HeadKind::App }) }
    else { *n = 0; Some(Head { k: kt, kind: HeadKind::Nat((h - di) >> 1) }) }
}

fn skip_subtree(cur: &mut u64, mut d: u64, outer_more: bool) -> Option<()> {
    let (mut pend, mut sp) = ([0u64; 32], 0usize);
    for _ in 0..MAX_STREAM_NODES {
        let h = decode_head(cur, d, outer_more || sp > 0)?;
        if h.kind == HeadKind::App {
            if sp >= pend.len() { return None; }
            d = d.checked_add(h.k)?; pend[sp] = d; sp += 1;
        } else if sp > 0 { sp -= 1; d = pend[sp]; } else { return Some(()); }
    }
    None
}

#[inline]
fn encode_leaf(k: u64, mut acc: u64) -> Option<u64> {
    if k >= GAMMA { return None; }
    for dp in (0..k).rev() { acc = acc.checked_mul(3)?.checked_add(dp)?; }
    Some(acc)
}

fn lam_const_unused_v0(mut cur: u64) -> Option<bool> {
    let root = decode_head(&mut cur, 0, false)?;
    if root.k == 0 { return Some(false); }
    match root.kind { HeadKind::Var(v) => return Some(v != 0), HeadKind::Nat(_) => return Some(true), HeadKind::App => {} }
    let (mut pend, mut sp, mut d) = ([0u64; 32], 1usize, root.k);
    pend[0] = d;
    for _ in 0..MAX_STREAM_NODES {
        let h = decode_head(&mut cur, d, sp > 0)?;
        match h.kind {
            HeadKind::Var(0) => return Some(false),
            HeadKind::App => { if sp >= pend.len() { return None; } d = d.checked_add(h.k)?; pend[sp] = d; sp += 1; }
            HeadKind::Var(_) | HeadKind::Nat(_) => if sp == 0 { return Some(true); } else { sp -= 1; d = pend[sp]; }
        }
    }
    None
}

fn check_self_normal_app(k0: u64, mut cur: u64) -> Option<bool> {
    let (mut pend, mut sp, mut d, mut expect_left) = ([0u64; 32], 1usize, k0, true);
    let (mut church_ok, mut has_nat) = (k0 == 2, false);
    pend[0] = d;
    for _ in 0..MAX_STREAM_NODES {
        let h = decode_head(&mut cur, d, sp > 0)?;
        if expect_left && (h.k > 0 || matches!(h.kind, HeadKind::Nat(_))) { return None; }
        if matches!(h.kind, HeadKind::Nat(_)) { has_nat = true; }
        if church_ok {
            if expect_left { if h.k != 0 || h.kind != HeadKind::Var(0) { church_ok = false; } }
            else if h.k != 0 || matches!(h.kind, HeadKind::Nat(_)) || matches!(h.kind, HeadKind::Var(v) if v != 1) { church_ok = false; }
        }
        if h.kind == HeadKind::App {
            if sp >= pend.len() { return None; }
            d = d.checked_add(h.k)?; pend[sp] = d; sp += 1; expect_left = true;
        } else if sp > 0 { sp -= 1; d = pend[sp]; expect_left = false; }
        else { return Some(church_ok && !has_nat); }
    }
    None
}

#[inline]
fn nat_pow_u64(n: u64, m: u64) -> Option<u64> {
    let val = if m <= 1 || n == 1 { m } else { m.checked_pow(u32::try_from(n).ok()?)? };
    val.checked_mul(3)?.checked_add(2)
}

enum FastStep { Normal { nf_eid: u64, steps: usize, church: bool }, Redirect { target: u64, steps: usize } }

fn stream_step_u64(cur: u64) -> Option<FastStep> {
    let mut c = cur;
    let root = decode_head(&mut c, 0, false)?;
    match root.kind {
        HeadKind::Var(v) => return Some(FastStep::Normal { nf_eid: cur, steps: 0, church: (root.k == 1 && v == 0) || (root.k == 2 && v == 1) }),
        HeadKind::Nat(_) => return Some(FastStep::Normal { nf_eid: cur, steps: 0, church: root.k == 0 }),
        HeadKind::App => {}
    }
    if root.k > 0 { return check_self_normal_app(root.k, c).map(|church| FastStep::Normal { nf_eid: cur, steps: 0, church }); }
    let lh = decode_head(&mut c, 0, true)?;
    match (lh.k, lh.kind) {
        (0, HeadKind::Nat(0)) => Some(FastStep::Normal { nf_eid: 0, steps: 1, church: true }),
        (0, HeadKind::Nat(n)) if c % 3 == 2 => Some(FastStep::Normal { nf_eid: nat_pow_u64(n, c / 3)?, steps: 1, church: true }),
        (0, HeadKind::Nat(_)) if c == 0 => Some(FastStep::Normal { nf_eid: 0, steps: 1, church: true }),
        (0, HeadKind::Nat(_)) if c.is_multiple_of(3) && lam_const_unused_v0(c) == Some(true) => Some(FastStep::Redirect { target: c, steps: 1 }),
        (1, HeadKind::Var(0)) => Some(FastStep::Redirect { target: c, steps: 1 }),
        (2, HeadKind::Var(0)) => {
            let mut rc = c;
            let rh = decode_head(&mut rc, 0, false)?;
            match rh.kind {
                HeadKind::Nat(m) => Some(FastStep::Normal { nf_eid: encode_leaf(rh.k + 1, m.checked_mul(3)?.checked_add(rh.k + 3)?)?, steps: 1, church: false }),
                HeadKind::Var(v) => Some(FastStep::Normal { nf_eid: encode_leaf(rh.k + 1, v + 1)?, steps: 1, church: rh.k == 1 && v == 0 }),
                HeadKind::App => None,
            }
        }
        (1, HeadKind::Nat(v)) => Some(FastStep::Normal { nf_eid: v.checked_mul(3)?.checked_add(2)?, steps: 1, church: true }),
        (k, HeadKind::Nat(v)) if k >= 2 => Some(FastStep::Normal { nf_eid: encode_leaf(k - 1, v.checked_mul(3)?.checked_add(k + 1)?)?, steps: 1, church: false }),
        (k, HeadKind::Var(v)) if k >= 2 && v >= 1 => Some(FastStep::Normal {
            nf_eid: encode_leaf(k - 1, v - 1)?, steps: 1, church: (k == 2 && v == 1) || (k == 3 && v == 2),
        }),
        (0, HeadKind::App) => stream_double_app(c),
        _ => None,
    }
}

fn stream_double_app(mut c: u64) -> Option<FastStep> {
    let l1 = decode_head(&mut c, 0, true)?;
    match (l1.k, l1.kind) {
        (0, HeadKind::Nat(0)) | (2, HeadKind::Var(1)) => { skip_subtree(&mut c, 0, true)?; Some(FastStep::Redirect { target: c, steps: 2 }) }
        (1, HeadKind::Nat(0)) => Some(FastStep::Normal { nf_eid: 0, steps: 2, church: true }),
        (2, HeadKind::Nat(v)) => Some(FastStep::Normal { nf_eid: v.checked_mul(3)?.checked_add(2)?, steps: 2, church: true }),
        (2, HeadKind::Var(0)) => {
            let l2 = decode_head(&mut c, 0, true)?;
            match l2.kind {
                HeadKind::Nat(m) => Some(FastStep::Normal { nf_eid: encode_leaf(l2.k, m.checked_mul(3)?.checked_add(l2.k + 2)?)?, steps: 2, church: l2.k == 0 }),
                HeadKind::Var(v) => Some(FastStep::Normal { nf_eid: encode_leaf(l2.k, v)?, steps: 2, church: (l2.k == 1 && v == 0) || (l2.k == 2 && v == 1) }),
                HeadKind::App => None,
            }
        }
        (1, HeadKind::Var(0)) | (0, HeadKind::Nat(_)) => {
            let n = if let HeadKind::Nat(v) = l1.kind { v } else { 1 };
            let l2 = decode_head(&mut c, 0, true)?;
            match (l2.k, l2.kind) {
                (0, HeadKind::Nat(0)) | (2, HeadKind::Var(1)) => Some(FastStep::Normal { nf_eid: 0, steps: 2, church: true }),
                (1, HeadKind::Var(0)) => Some(FastStep::Redirect { target: c, steps: 2 }),
                (1, HeadKind::Nat(v)) => Some(FastStep::Normal { nf_eid: v.checked_mul(3)?.checked_add(2)?, steps: 2, church: true }),
                (0, HeadKind::Nat(m)) if c % 3 == 2 => {
                    let mn = if m <= 1 || n == 1 { m } else { m.checked_pow(u32::try_from(n).ok()?)? };
                    Some(FastStep::Normal { nf_eid: nat_pow_u64(mn, c / 3)?, steps: 2, church: true })
                }
                (0, HeadKind::Nat(_)) if c == 0 && l1.k == 1 => Some(FastStep::Normal { nf_eid: 0, steps: 2, church: true }),
                _ => None,
            }
        }
        _ => None,
    }
}

#[inline]
pub(crate) fn chase_u64(mut cur: u64, mut total_steps: usize, budget: EvalBudget, seed: Option<&[SeedEntry]>) -> StreamOutcome {
    for _ in 0..MAX_CHASE_HOPS {
        if cur % 3 == 2 {
            return if total_steps == 0 { StreamOutcome::DirectNat { nf_eid: cur } }
                else { StreamOutcome::NormalU64 { nf_eid: cur, steps: total_steps, church_readable: true } };
        }
        if let Some(&e) = seed.and_then(|t| t.get(cur as usize)) {
            let s = total_steps.saturating_add(e.steps as usize);
            match e.kind {
                SeedKind::NormalU64 if s <= budget.max_steps => return StreamOutcome::NormalU64 { nf_eid: e.val, steps: s, church_readable: (e.flags & 2) != 0 },
                SeedKind::NormalNoU64 if s <= budget.max_steps => return StreamOutcome::SeedNormalNoU64 { steps: s, direct_nat: (e.flags & 1) != 0, church_readable: (e.flags & 2) != 0 },
                SeedKind::Cycle if s <= budget.max_steps => return StreamOutcome::Cycle { steps: s },
                SeedKind::NonTerminating if budget.max_steps >= EvalBudget::default().max_steps => return StreamOutcome::NonTerminating { steps: s },
                _ => {}
            }
        }
        if let Some(step) = stream_step_u64(cur) {
            match step {
                FastStep::Normal { nf_eid, steps, church } if total_steps.saturating_add(steps) <= budget.max_steps => return StreamOutcome::NormalU64 { nf_eid, steps: total_steps + steps, church_readable: church },
                FastStep::Redirect { target, steps } if total_steps.saturating_add(steps) <= budget.max_steps => { cur = target; total_steps += steps; continue; }
                _ => break,
            }
        }
        match resolve_affine_u64(cur) {
            Some(AffineOutcome::DirectNat { nf_eid }) => return StreamOutcome::NormalU64 { nf_eid, steps: total_steps, church_readable: true },
            Some(AffineOutcome::Normal { nf_eid, steps, church_readable }) if total_steps.saturating_add(steps) <= budget.max_steps => return StreamOutcome::NormalU64 { nf_eid, steps: total_steps + steps, church_readable },
            Some(AffineOutcome::Redirect { target_eid, steps }) if total_steps.saturating_add(steps) <= budget.max_steps && target_eid != cur => { cur = target_eid; total_steps += steps; continue; }
            _ => break,
        }
    }
    StreamOutcome::Fallback { target_eid: cur, steps: total_steps }
}

/// Resolve one closed `u64` EID given its pre-sieved `(meta, val)` slot.
#[inline]
pub(crate) fn resolve_sieved_u64(eid: u64, sieve_meta: u32, sieve_val: u64, budget: EvalBudget, seed: Option<&[SeedEntry]>) -> StreamOutcome {
    if eid % 3 == 2 { return StreamOutcome::DirectNat { nf_eid: eid }; }
    let (tag, steps) = (sieve_meta & TAG_MASK, (sieve_meta >> 3) as usize);
    if tag == TAG_NORMAL && steps <= budget.max_steps { return StreamOutcome::NormalU64 { nf_eid: sieve_val, steps, church_readable: (sieve_meta & CHURCH_BIT) != 0 }; }
    if tag == TAG_REDIRECT && steps <= budget.max_steps { return chase_u64(sieve_val, steps, budget, seed); }
    chase_u64(eid, 0, budget, seed)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::eval::EvalStatus;
    use crate::session::EvalSession;
    use pimp_codec::encode_eid;

    #[test]
    fn seed_entry_size_and_exhaustive_20k_parity_with_session() {
        assert!(core::mem::size_of::<SeedEntry>() <= 16);
        let (budget, mut session, mut buf) = (EvalBudget::default(), EvalSession::default(), SieveBuf::default());
        for lo in (0u64..20_000).step_by(SIEVE_CHUNK_SIZE) {
            let len = SIEVE_CHUNK_SIZE.min((20_000 - lo) as usize);
            project_block_u64(lo, len, &mut buf);
            for i in 0..len {
                let eid = lo + i as u64;
                let expr = decode_eid_u64_fast(eid, 0).unwrap();
                let res = session.eval_expr_fast(&expr, 0, budget);
                match resolve_sieved_u64(eid, buf.meta[i], buf.vals[i], budget, None) {
                    StreamOutcome::DirectNat { nf_eid } => assert_eq!((res.status, res.steps, nf_eid), (EvalStatus::NormalForm, 0, eid)),
                    StreamOutcome::NormalU64 { nf_eid, church_readable, .. } => {
                        assert_eq!(res.status, EvalStatus::NormalForm, "eid={eid}");
                        assert_eq!(encode_eid(res.expr.as_ref().unwrap(), 0).unwrap(), num_bigint::BigUint::from(nf_eid), "nf eid={eid}");
                        let ch = res.sym_nat.is_some() || session.eval_expr_as_sym_nat(res.expr.as_ref().unwrap(), 0, budget).is_some();
                        assert_eq!(ch, church_readable, "church eid={eid}");
                    }
                    StreamOutcome::Fallback { target_eid, steps } if steps > 0 => {
                        let te = decode_eid_u64_fast(target_eid, 0).unwrap();
                        let tres = session.eval_expr_fast(&te, 0, EvalBudget { max_steps: budget.max_steps.saturating_sub(steps), ..budget });
                        assert_eq!(res.status, tres.status, "eid={eid} -> {target_eid}");
                        if res.status == EvalStatus::NormalForm { assert_eq!(res.expr, tres.expr, "eid={eid}"); }
                    }
                    StreamOutcome::Fallback { .. } => {}
                    _ => unreachable!(),
                }
            }
        }
    }
}
