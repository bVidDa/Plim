//! Bridged `PEID`, `FID`, and `PFID` compilers to Limb (`Vec<limb_codec::Node>` and `Rank`).
//!
//! Zero floating-point arithmetic. `wasm32`-clean.

use crate::eid::{CodecError, Expr, Node as PimpNode, NodeKind};
use crate::fid::{lower_single_output, Func};
use crate::interop::{pimp_to_limb_nodes, InteropError, NatToLimb};
use crate::peid::{BridgedExpr, BridgedFunc};
use crate::pid_compile::{add_d, add_u, pid_to_limb_nodes_with, PidCompileOpts};
use num_bigint::BigUint;
use num_traits::Zero;

fn limb_ctx(ctx: u64, s: &NatToLimb<'_>) -> Result<u64, InteropError> {
    match s {
        NatToLimb::AbstractAsFree { nat_table, .. } => add_d(ctx, nat_table.len() as u64),
        _ => Ok(ctx),
    }
}

fn wrap_bridged(
    pids: &[BigUint],
    strat: &mut NatToLimb<'_>,
    opts: PidCompileOpts,
    build: impl FnOnce(u64, &mut NatToLimb<'_>) -> Result<Vec<limb_codec::Node>, InteropError>,
) -> Result<Vec<limb_codec::Node>, InteropError> {
    let p = u64::try_from(pids.len()).map_err(|_| InteropError::DepthOverflow)?;
    if pids
        .iter()
        .enumerate()
        .any(|(i, pid)| pid.is_zero() || (i > 0 && *pid <= pids[i - 1]))
    {
        return Err(InteropError::Codec(CodecError::InvalidPidTable));
    }
    if p > 0 && matches!(strat, NatToLimb::AbstractAsFree { base_level, .. } if *base_level != 0) {
        return Err(InteropError::DepthOverflow);
    }
    let mut body = build(p, strat)?;
    if pids.is_empty() {
        return Ok(body);
    }
    if body.is_empty() {
        return Err(InteropError::Codec(CodecError::EmptyExpr));
    }
    let (nat_shift, pn) = (limb_ctx(0, strat)?, pids.len());
    let (mut compiled, mut total) = (Vec::with_capacity(pn), add_u(pn, body.len())?);
    for pid in pids {
        let (n, _) = pid_to_limb_nodes_with(pid, opts)?;
        total = add_u(total, n.len())?;
        compiled.push(n);
    }
    let mut out = vec![limb_codec::Node::app(0, 0); pn];
    out.reserve(total - pn);
    body[0].k = add_d(body[0].k, p)?;
    for mut n in body {
        if n.is_app() {
            n.right = add_u(n.right, pn)?;
        }
        out.push(n);
    }
    for (i, nodes) in compiled.into_iter().enumerate() {
        let off = out.len();
        out[pn - 1 - i].right = off;
        for mut n in nodes {
            if n.is_app() {
                n.right = add_u(n.right, off)?;
            } else if nat_shift > 0 {
                n.v = add_d(n.v, nat_shift)?;
            }
            out.push(n);
        }
    }
    Ok(out)
}

/// Compile a bridged Pimp expression (`PEID`) into `((λP_0..P_{p-1}. <expr>) L_0) ... L_{p-1}`.
pub fn peid_to_limb_nodes(
    be: &BridgedExpr,
    nat_strategy: &mut NatToLimb<'_>,
) -> Result<Vec<limb_codec::Node>, InteropError> {
    peid_to_limb_nodes_with(be, nat_strategy, PidCompileOpts::default())
}

/// Compile a bridged Pimp expression (`PEID`) with explicit [`PidCompileOpts`].
pub fn peid_to_limb_nodes_with(
    be: &BridgedExpr,
    nat_strategy: &mut NatToLimb<'_>,
    opts: PidCompileOpts,
) -> Result<Vec<limb_codec::Node>, InteropError> {
    wrap_bridged(&be.pids, nat_strategy, opts, |p, s| {
        pimp_to_limb_nodes(&be.expr, p, s)
    })
}

/// Compile a bridged Pimp expression (`PEID`) directly into a Limb `LID` ([`limb_codec::Rank`]).
pub fn peid_to_lid(
    be: &BridgedExpr,
    nat_strategy: &mut NatToLimb<'_>,
) -> Result<limb_codec::Rank, InteropError> {
    peid_to_lid_with(be, nat_strategy, PidCompileOpts::default())
}

/// Compile a bridged Pimp expression (`PEID`) into a Limb `LID` with explicit [`PidCompileOpts`].
pub fn peid_to_lid_with(
    be: &BridgedExpr,
    nat_strategy: &mut NatToLimb<'_>,
    opts: PidCompileOpts,
) -> Result<limb_codec::Rank, InteropError> {
    let nodes = peid_to_limb_nodes_with(be, nat_strategy, opts)?;
    limb_codec::encode(&nodes, limb_ctx(0, nat_strategy)?).ok_or(InteropError::LimbEncodeFailed)
}

/// Compile a Pimp [`Func`] (`FID`) at `context` into a Limb node tape (1-output via
/// `lower_single_output`, multi-output via CPS `λx_0..x_{k-1}. (assigns...) (λcont. cont R_0 ... R_{m-1})`).
pub fn fid_to_limb_nodes(
    func: &Func,
    context: u64,
    nat_strategy: &mut NatToLimb<'_>,
) -> Result<Vec<limb_codec::Node>, InteropError> {
    if func.returns.is_empty() {
        return Err(InteropError::Codec(CodecError::EmptyReturns));
    }
    if func.returns.len() == 1 {
        return pimp_to_limb_nodes(
            &lower_single_output(func).ok_or(InteropError::Codec(CodecError::EmptyExpr))?,
            context,
            nat_strategy,
        );
    }
    let (ret_d, m) = (
        add_d(add_d(context, func.arity)?, func.assigns.len() as u64)?,
        func.returns.len(),
    );
    let mut cps = Vec::with_capacity(
        m + 1 + func.returns.iter().map(|r| r.nodes.len()).sum::<usize>(),
    );
    for i in 0..m {
        cps.push(PimpNode {
            k: u64::from(i == 0),
            kind: NodeKind::App { right: 0 },
        });
    }
    cps.push(PimpNode {
        k: 0,
        kind: NodeKind::Var(ret_d),
    });
    for (j, ret) in func.returns.iter().enumerate() {
        if ret.nodes.is_empty() {
            return Err(InteropError::Codec(CodecError::EmptyExpr));
        }
        let off = cps.len();
        cps[m - 1 - j].kind = NodeKind::App { right: off };
        for n in &ret.nodes {
            let kind = match &n.kind {
                NodeKind::App { right } => NodeKind::App {
                    right: add_u(*right, off)?,
                },
                NodeKind::Var(v) if *v >= ret_d => NodeKind::Var(add_d(*v, 1)?),
                other => other.clone(),
            };
            cps.push(PimpNode { k: n.k, kind });
        }
    }
    let wrapped = Func {
        arity: func.arity,
        assigns: func.assigns.clone(),
        returns: vec![Expr { nodes: cps }],
    };
    pimp_to_limb_nodes(
        &lower_single_output(&wrapped).ok_or(InteropError::Codec(CodecError::EmptyExpr))?,
        context,
        nat_strategy,
    )
}

/// Compile a bridged Pimp function (`PFID`) into `((λP_0..P_{p-1}. <func>) L_0) ... L_{p-1}`.
pub fn pfid_to_limb_nodes(
    bf: &BridgedFunc,
    nat_strategy: &mut NatToLimb<'_>,
) -> Result<Vec<limb_codec::Node>, InteropError> {
    pfid_to_limb_nodes_with(bf, nat_strategy, PidCompileOpts::default())
}

/// Compile a bridged Pimp function (`PFID`) with explicit [`PidCompileOpts`].
pub fn pfid_to_limb_nodes_with(
    bf: &BridgedFunc,
    nat_strategy: &mut NatToLimb<'_>,
    opts: PidCompileOpts,
) -> Result<Vec<limb_codec::Node>, InteropError> {
    wrap_bridged(&bf.pids, nat_strategy, opts, |p, s| {
        fid_to_limb_nodes(&bf.func, p, s)
    })
}

/// Compile a bridged Pimp function (`PFID`) directly into a Limb `LID` ([`limb_codec::Rank`]).
pub fn pfid_to_lid(
    bf: &BridgedFunc,
    nat_strategy: &mut NatToLimb<'_>,
) -> Result<limb_codec::Rank, InteropError> {
    pfid_to_lid_with(bf, nat_strategy, PidCompileOpts::default())
}

/// Compile a bridged Pimp function (`PFID`) into a Limb `LID` with explicit [`PidCompileOpts`].
pub fn pfid_to_lid_with(
    bf: &BridgedFunc,
    nat_strategy: &mut NatToLimb<'_>,
    opts: PidCompileOpts,
) -> Result<limb_codec::Rank, InteropError> {
    let nodes = pfid_to_limb_nodes_with(bf, nat_strategy, opts)?;
    limb_codec::encode(&nodes, limb_ctx(0, nat_strategy)?).ok_or(InteropError::LimbEncodeFailed)
}
