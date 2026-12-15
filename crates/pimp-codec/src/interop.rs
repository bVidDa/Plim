//! Lossless interoperability between Pimp (`eid-v1` [`Expr`]) and Limb (`nuevo-lambda`
//! [`limb_codec::Node`] / [`limb_codec::Rank`]).
//!
//! Zero floating-point arithmetic (`0` floats). `wasm32`-clean.

use crate::eid::{decode_eid, encode_eid, CodecError, Expr, Node, NodeKind};
use num_bigint::BigUint;
use num_traits::{ToPrimitive, Zero};
use std::collections::HashMap;

/// Errors returned during `Pimp <-> Limb` conversion.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum InteropError {
    NatRejected,
    NatTooLarge { val: BigUint, max: u64 },
    DepthOverflow,
    LimbEncodeFailed,
    Codec(CodecError),
}

impl core::fmt::Display for InteropError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::NatRejected => write!(f, "Nat leaf rejected by NatToLimb::Reject"),
            Self::NatTooLarge { val, max } => write!(f, "Nat {val} exceeds unfold limit {max}"),
            Self::DepthOverflow => write!(f, "binder depth or variable level overflowed u64"),
            Self::LimbEncodeFailed => write!(f, "failed to encode Limb node tape into Rank"),
            Self::Codec(err) => write!(f, "{err}"),
        }
    }
}

impl std::error::Error for InteropError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        if let Self::Codec(err) = self { Some(err) } else { None }
    }
}

impl From<CodecError> for InteropError {
    #[inline]
    fn from(err: CodecError) -> Self {
        Self::Codec(err)
    }
}

/// Strategy for translating Pimp [`NodeKind::Nat`] leaves into pure-beta Limb lambda terms.
#[derive(Debug)]
pub enum NatToLimb<'a> {
    /// Reject any expression containing a `Nat` leaf (`Nat`-free `EID`s only).
    Reject,
    /// Exact pure-beta Church numeral unfolding `Nat(c) -> \f x. f^c x` for `c <= max_nat`.
    Unfold { max_nat: u64 },
    /// `O(log c)` balanced binary Church arithmetic (`0, 1, 2`, `add`, `mul`, `pow`)
    /// with tree depth `O(log log c) << 64`.
    BalancedBinary,
    /// Deduplicate `Nat(c)` leaves into `nat_table` and abstract them as free variables
    /// at levels `base_level + idx`, shifting original levels `>= base_level` up by
    /// `nat_table.len()` so binders remain capture-free.
    AbstractAsFree { nat_table: &'a mut Vec<BigUint>, base_level: u64 },
}

#[inline]
fn add_depth(a: u64, b: u64) -> Result<u64, InteropError> {
    a.checked_add(b).ok_or(InteropError::DepthOverflow)
}

#[inline]
fn checked_var(k: u64, level: u64) -> Result<limb_codec::Node, InteropError> {
    if level == limb_codec::APP {
        return Err(InteropError::DepthOverflow);
    }
    Ok(limb_codec::Node::var(k, level))
}

/// Emit exact pure-beta Church numeral `\f x. f^n x` with `k_outer` extra lambdas at `depth`.
fn emit_church_u64(
    n: u64, k_outer: u64, depth: u64, out: &mut Vec<limb_codec::Node>,
) -> Result<(), InteropError> {
    let d_inner = add_depth(depth, k_outer)?;
    let _d_body = add_depth(d_inner, 2)?;
    let k_total = add_depth(k_outer, 2)?;
    let (f_lvl, x_lvl) = (d_inner, d_inner + 1);
    if n == 0 {
        out.push(limb_codec::Node::var(k_total, x_lvl));
        return Ok(());
    }
    let count = usize::try_from(n).map_err(|_| InteropError::DepthOverflow)?;
    let base = out.len();
    out.reserve(count.saturating_mul(2).saturating_add(1));
    for i in 0..count {
        out.push(limb_codec::Node::app(if i == 0 { k_total } else { 0 }, base + 2 * i + 2));
        out.push(limb_codec::Node::var(0, f_lvl));
    }
    out.push(limb_codec::Node::var(0, x_lvl));
    Ok(())
}

/// Emit `2^half` (`half >= 1`) as pure-beta `2` (`half == 1`) or `(balanced(half)) 2`.
fn emit_pow2(
    half: u64, k_outer: u64, depth: u64, out: &mut Vec<limb_codec::Node>,
) -> Result<(), InteropError> {
    if half <= 1 {
        return emit_church_u64(2, k_outer, depth, out);
    }
    let d_inner = add_depth(depth, k_outer)?;
    let app = out.len();
    out.push(limb_codec::Node::app(k_outer, 0));
    emit_balanced(&BigUint::from(half), 0, d_inner, out)?;
    out[app].right = out.len();
    emit_church_u64(2, 0, d_inner, out)
}

/// Emit `hi * 2^half` (`hi >= 1`, `half >= 1`) using pure-beta `\f. hi (pow2 f)`.
fn emit_shifted(
    hi: &BigUint, half: u64, k_outer: u64, depth: u64, out: &mut Vec<limb_codec::Node>,
) -> Result<(), InteropError> {
    if hi.to_u64() == Some(1) {
        return emit_pow2(half, k_outer, depth, out);
    }
    let d_inner = add_depth(depth, k_outer)?;
    let (d1, k_mul) = (add_depth(d_inner, 1)?, add_depth(k_outer, 1)?);
    let outer = out.len();
    out.push(limb_codec::Node::app(k_mul, 0));
    emit_balanced(hi, 0, d1, out)?;
    out[outer].right = out.len();
    let right = out.len();
    out.push(limb_codec::Node::app(0, 0));
    emit_pow2(half, 0, d1, out)?;
    out[right].right = out.len();
    out.push(limb_codec::Node::var(0, d_inner));
    Ok(())
}

/// Emit an `O(log c)` balanced binary Church numeral for `c` with recursion depth
/// `O(log log c)`: `0 -> \f x. x`, `1 -> \f x. f x`, `2 -> \f x. f (f x)`, and for
/// `c >= 3`, split `c = hi * 2^half + lo` (`half = bits / 2`) via pure-beta `add`/`mul`/`pow`.
fn emit_balanced(
    c: &BigUint, k_outer: u64, depth: u64, out: &mut Vec<limb_codec::Node>,
) -> Result<(), InteropError> {
    if let Some(small) = c.to_u64().filter(|&v| v <= 2) {
        return emit_church_u64(small, k_outer, depth, out);
    }
    let half = c.bits() / 2;
    let half_usize = usize::try_from(half).map_err(|_| InteropError::DepthOverflow)?;
    let hi = c >> half_usize;
    let lo = c - (&hi << half_usize);
    if lo.is_zero() {
        return emit_shifted(&hi, half, k_outer, depth, out);
    }
    let d_inner = add_depth(depth, k_outer)?;
    let (d2, k_add) = (add_depth(d_inner, 2)?, add_depth(k_outer, 2)?);
    let (f_lvl, x_lvl) = (d_inner, d_inner + 1);
    // \f x. (shifted f) ((lo f) x)
    let outer = out.len();
    out.push(limb_codec::Node::app(k_add, 0));
    let left = out.len();
    out.push(limb_codec::Node::app(0, 0));
    emit_shifted(&hi, half, 0, d2, out)?;
    out[left].right = out.len();
    out.push(limb_codec::Node::var(0, f_lvl));
    out[outer].right = out.len();
    let right = out.len();
    out.push(limb_codec::Node::app(0, 0));
    let lo_f = out.len();
    out.push(limb_codec::Node::app(0, 0));
    emit_balanced(&lo, 0, d2, out)?;
    out[lo_f].right = out.len();
    out.push(limb_codec::Node::var(0, f_lvl));
    out[right].right = out.len();
    out.push(limb_codec::Node::var(0, x_lvl));
    Ok(())
}

/// Convert a Pimp [`Expr`] at binder depth `context` into a preorder `Vec<limb_codec::Node>`
/// with exact `right` jump indices.
pub fn pimp_to_limb_nodes(
    expr: &Expr,
    context: u64,
    strategy: &mut NatToLimb<'_>,
) -> Result<Vec<limb_codec::Node>, InteropError> {
    if expr.nodes.is_empty() {
        return Err(InteropError::Codec(CodecError::EmptyExpr));
    }

    // Pass 1 for AbstractAsFree: deduplicate Nat leaves into `nat_table`.
    let mut index_map: HashMap<BigUint, u64> = HashMap::new();
    let mut orig_len = 0usize;
    let abs_shift = if let NatToLimb::AbstractAsFree { nat_table, base_level } = strategy {
        orig_len = nat_table.len();
        for (i, existing) in nat_table.iter().enumerate() {
            index_map.entry(existing.clone()).or_insert(i as u64);
        }
        for node in &expr.nodes {
            if let NodeKind::Nat(c) = &node.kind {
                if !index_map.contains_key(c) {
                    let idx = u64::try_from(nat_table.len()).map_err(|_| InteropError::DepthOverflow)?;
                    nat_table.push(c.clone());
                    index_map.insert(c.clone(), idx);
                }
            }
        }
        let extra = u64::try_from(nat_table.len()).map_err(|_| InteropError::DepthOverflow)?;
        Some((*base_level, extra))
    } else {
        None
    };

    let mut out = Vec::with_capacity(expr.nodes.len());
    let mut pending: Vec<(usize, u64)> = Vec::new();
    let (mut d, mut finished) = (context, false);

    let res: Result<(), InteropError> = (|| {
        for node in &expr.nodes {
            if finished {
                return Err(InteropError::Codec(CodecError::TrailingNodes));
            }
            let d_inner = add_depth(d, node.k)?;
            if let Some((_, extra)) = abs_shift {
                add_depth(d_inner, extra)?;
            }
            match &node.kind {
                NodeKind::App { .. } => {
                    pending.push((out.len(), d_inner));
                    out.push(limb_codec::Node::app(node.k, 0));
                    d = d_inner;
                    continue;
                }
                NodeKind::Var(v) => {
                    if *v >= d_inner {
                        return Err(InteropError::Codec(CodecError::VarOutOfRange {
                            var: *v, depth: d_inner,
                        }));
                    }
                    let lvl = match abs_shift {
                        Some((base, extra)) if *v >= base => add_depth(*v, extra)?,
                        _ => *v,
                    };
                    out.push(checked_var(node.k, lvl)?);
                }
                NodeKind::Nat(c) => match strategy {
                    NatToLimb::Reject => return Err(InteropError::NatRejected),
                    NatToLimb::Unfold { max_nat } => {
                        let Some(n) = c.to_u64().filter(|&val| val <= *max_nat) else {
                            return Err(InteropError::NatTooLarge { val: c.clone(), max: *max_nat });
                        };
                        emit_church_u64(n, node.k, d, &mut out)?;
                    }
                    NatToLimb::BalancedBinary => emit_balanced(c, node.k, d, &mut out)?,
                    NatToLimb::AbstractAsFree { base_level, .. } => {
                        out.push(checked_var(node.k, add_depth(*base_level, index_map[c])?)?);
                    }
                },
            }
            if let Some((parent_idx, parent_d)) = pending.pop() {
                out[parent_idx].right = out.len();
                d = parent_d;
            } else {
                finished = true;
            }
        }
        if !finished || !pending.is_empty() {
            return Err(InteropError::Codec(CodecError::UnclosedApp));
        }
        Ok(())
    })();

    if let Err(err) = res {
        if let NatToLimb::AbstractAsFree { nat_table, .. } = strategy {
            nat_table.truncate(orig_len);
        }
        return Err(err);
    }
    Ok(out)
}

/// Exact 1-to-1 preorder mapping from Limb `&[limb_codec::Node]` to Pimp [`Expr`].
pub fn limb_nodes_to_pimp(nodes: &[limb_codec::Node]) -> Expr {
    let nodes = nodes.iter().map(|n| Node {
        k: n.k,
        kind: if n.v == limb_codec::APP { NodeKind::App { right: n.right } } else { NodeKind::Var(n.v) },
    }).collect();
    Expr { nodes }
}

/// Reverse [`NatToLimb::AbstractAsFree`]: replace `Var(v)` in
/// `base_level..base_level + nat_table.len()` with `Nat(nat_table[v - base_level])`
/// and shift higher variable levels down by `nat_table.len()`.
pub fn substitute_abstracted_nats(expr: &Expr, base_level: u64, nat_table: &[BigUint]) -> Expr {
    let extra = nat_table.len() as u64;
    let nodes = expr.nodes.iter().map(|n| Node {
        k: n.k,
        kind: match &n.kind {
            NodeKind::Var(v) => match v.checked_sub(base_level) {
                Some(off) if off < extra => NodeKind::Nat(nat_table[off as usize].clone()),
                Some(_) => NodeKind::Var(*v - extra),
                None => NodeKind::Var(*v),
            },
            other => other.clone(),
        },
    }).collect();
    Expr { nodes }
}

/// Convert a Pimp `EID` at binder depth `context` into a Limb `LID` ([`limb_codec::Rank`]).
pub fn eid_to_lid(
    eid: &BigUint,
    context: u64,
    strategy: &mut NatToLimb<'_>,
) -> Result<limb_codec::Rank, InteropError> {
    let expr = decode_eid(eid, context)?;
    let nodes = pimp_to_limb_nodes(&expr, context, strategy)?;
    let limb_ctx = match strategy {
        NatToLimb::AbstractAsFree { nat_table, .. } => add_depth(context, nat_table.len() as u64)?,
        _ => context,
    };
    limb_codec::encode(&nodes, limb_ctx).ok_or(InteropError::LimbEncodeFailed)
}

/// Convert a Limb `LID` ([`limb_codec::Rank`]) at binder depth `context` into a Pimp `EID`.
pub fn lid_to_eid(rank: &limb_codec::Rank, context: u64) -> Result<BigUint, CodecError> {
    let mut nodes = Vec::new();
    rank.decode(context, &mut nodes).ok_or(CodecError::DepthOverflow)?;
    encode_eid(&limb_nodes_to_pimp(&nodes), context)
}

#[cfg(test)]
mod tests {
    use super::*;
    use limb_codec::prelude::{decode_church, is_valid_closed};

    fn nat_expr(c: BigUint) -> Expr {
        Expr { nodes: vec![Node { k: 0, kind: NodeKind::Nat(c) }] }
    }

    fn app_depth(nodes: &[limb_codec::Node]) -> usize {
        let (mut stack, mut cur, mut max_d) = (Vec::new(), 0usize, 0usize);
        for node in nodes {
            if node.v == limb_codec::APP {
                cur += 1;
                max_d = max_d.max(cur);
                stack.push(cur);
            } else if let Some(d) = stack.pop() {
                cur = d;
            }
        }
        max_d
    }

    #[derive(Clone)]
    enum Val { Clo(usize, u64, Vec<Val>), Inc, Num(u64) }

    fn eval_node(nodes: &[limb_codec::Node], idx: usize, skip: u64, env: Vec<Val>) -> Val {
        let n = nodes[idx];
        if n.k > skip { return Val::Clo(idx, n.k - skip, env); }
        if n.v != limb_codec::APP { return env[n.v as usize].clone(); }
        let (f, a) = (eval_node(nodes, idx + 1, 0, env.clone()), eval_node(nodes, n.right, 0, env));
        apply_val(nodes, f, a)
    }

    fn apply_val(nodes: &[limb_codec::Node], f: Val, a: Val) -> Val {
        match f {
            Val::Clo(idx, rem, mut env) => { env.push(a); eval_node(nodes, idx, nodes[idx].k - (rem - 1), env) }
            Val::Inc => match a { Val::Num(x) => Val::Num(x + 1), _ => panic!("expected Num") },
            Val::Num(_) => panic!("cannot apply Num"),
        }
    }

    fn eval_church_u64(nodes: &[limb_codec::Node]) -> u64 {
        let g = apply_val(nodes, eval_node(nodes, 0, 0, Vec::new()), Val::Inc);
        match apply_val(nodes, g, Val::Num(0)) { Val::Num(n) => n, _ => panic!("expected Num") }
    }

    #[test]
    fn lid_eid_roundtrip_context_0_and_1() {
        for ctx in [0u64, 1u64] {
            for lid in 0u64..5_000 {
                let rank = limb_codec::Rank::from(lid);
                let eid = lid_to_eid(&rank, ctx).unwrap();
                let back = eid_to_lid(&eid, ctx, &mut NatToLimb::Reject).unwrap();
                assert_eq!(back, rank, "mismatch at ctx={ctx}, lid={lid}");
            }
        }
        assert_eq!(
            eid_to_lid(&BigUint::from(2u32), 0, &mut NatToLimb::Reject),
            Err(InteropError::NatRejected)
        );
    }

    #[test]
    fn unfold_matches_decode_church() {
        for n in [0u64, 1, 2, 5] {
            let mut s = NatToLimb::Unfold { max_nat: 5 };
            let nodes = pimp_to_limb_nodes(&nat_expr(BigUint::from(n)), 0, &mut s).unwrap();
            assert!(is_valid_closed(&nodes));
            assert_eq!(decode_church(&nodes), Some(BigUint::from(n)));
        }
        let mut s = NatToLimb::Unfold { max_nat: 5 };
        assert_eq!(
            pimp_to_limb_nodes(&nat_expr(BigUint::from(6u32)), 0, &mut s),
            Err(InteropError::NatTooLarge { val: BigUint::from(6u32), max: 5 })
        );
    }

    #[test]
    fn abstract_as_free_and_substitute_roundtrip() {
        let huge = BigUint::from(10u32).pow(30);
        // λv0. λv1. (v0 Nat(10^30)) (v1 Nat(10^30))
        let expr = Expr {
            nodes: vec![
                Node { k: 2, kind: NodeKind::App { right: 4 } },
                Node { k: 0, kind: NodeKind::App { right: 3 } },
                Node { k: 0, kind: NodeKind::Var(0) },
                Node { k: 0, kind: NodeKind::Nat(huge.clone()) },
                Node { k: 0, kind: NodeKind::App { right: 6 } },
                Node { k: 0, kind: NodeKind::Var(1) },
                Node { k: 0, kind: NodeKind::Nat(huge.clone()) },
            ],
        };
        let mut table = Vec::new();
        let mut strat = NatToLimb::AbstractAsFree { nat_table: &mut table, base_level: 0 };
        let nodes = pimp_to_limb_nodes(&expr, 0, &mut strat).unwrap();
        assert_eq!(table, vec![huge.clone()]);
        assert!(limb_codec::encode(&nodes, 1).is_some());
        assert_eq!(substitute_abstracted_nats(&limb_nodes_to_pimp(&nodes), 0, &table), expr);

        // Open context = 1 with free var v0, lambda binder v1, and Nat(10^30).
        let open = Expr {
            nodes: vec![
                Node { k: 1, kind: NodeKind::App { right: 4 } },
                Node { k: 0, kind: NodeKind::App { right: 3 } },
                Node { k: 0, kind: NodeKind::Var(0) },
                Node { k: 0, kind: NodeKind::Nat(huge) },
                Node { k: 0, kind: NodeKind::Var(1) },
            ],
        };
        let mut open_table = Vec::new();
        let mut open_s = NatToLimb::AbstractAsFree { nat_table: &mut open_table, base_level: 1 };
        let open_nodes = pimp_to_limb_nodes(&open, 1, &mut open_s).unwrap();
        assert!(limb_codec::encode(&open_nodes, 2).is_some());
        assert_eq!(substitute_abstracted_nats(&limb_nodes_to_pimp(&open_nodes), 1, &open_table), open);
    }

    #[test]
    fn balanced_binary_valid_exact_and_shallow() {
        for c in [0u64, 1, 2, 3, 7, 42] {
            let mut s = NatToLimb::BalancedBinary;
            let nodes = pimp_to_limb_nodes(&nat_expr(BigUint::from(c)), 0, &mut s).unwrap();
            assert!(is_valid_closed(&nodes), "invalid closed tree for c={c}");
            assert!(limb_codec::encode(&nodes, 0).is_some());
            if c <= 2 {
                assert_eq!(decode_church(&nodes), Some(BigUint::from(c)));
            }
            assert_eq!(eval_church_u64(&nodes), c);
            assert!(app_depth(&nodes) < 30);
        }
        let mut s = NatToLimb::BalancedBinary;
        let big = pimp_to_limb_nodes(&nat_expr(BigUint::from(10u32).pow(20)), 0, &mut s).unwrap();
        assert!(is_valid_closed(&big));
        assert!(limb_codec::encode(&big, 0).is_some());
        assert!(app_depth(&big) < 30, "depth was {}", app_depth(&big));
    }
}
