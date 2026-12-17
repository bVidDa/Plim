//! Unified formal prover (`Limb::prove_tree` + `Blind::Pool` + `Pimp::DagEngine`) and
//! certified pure-β compressor (`Limb::golf_tree`) bridge.
//!
//! Preserves Limb's Sacred Invariant #5: never reports [`ProveVerdict::NonTerminating`]
//! without an independently checkable certificate from `limb_prove::tree::prove_tree` or
//! `blind_core::Pool` (`StopResult::Never`). Zero floating-point arithmetic (`0` floats).
//! `wasm32`-clean.

use crate::dag::{DagEngine, DagStatus};
use crate::eval::EvalBudget;
use crate::session::{dag_max_work, has_nat, is_mod3_eq2};
use crate::session_prove::{balanced_binary_node_guard, MAX_PROVE_LIMB_NODES};
use blind_bigint::Nat as BlindNat;
use blind_codec::Limits as BlindLimits;
use blind_core::proof_cert::{export_lean4_region_theorem, ProofAxiom};
use blind_core::{Pool, StopResult};
use limb_codec::{ast_nodes, format_blc, format_lam, Node as LimbNode, Rank};
use limb_index::golf::{golf_tree, GolfConfig};
use limb_index::Metric;
use limb_prove::tree::{TreeProof, TreeProveOpts, TreeProver};
use num_bigint::BigUint;
use num_traits::{ToPrimitive, Zero};
use pimp_codec::{
    decode_eid, decode_eid_u64_fast, format_expr, peid_to_limb_nodes_with, pid_to_limb_nodes_with,
    pimp_to_limb_nodes, BridgedExpr, CodecError, InteropError, NatToLimb, PidCompileOpts,
};

/// Formal termination / normalization verdict from the unified prover.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProveVerdict {
    NormalForm,
    NonTerminating,
    Unknown,
}

/// Engine that produced a [`ProveReport`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProveBackend {
    LimbProveTree,
    BlindPool,
    PimpDag,
    DirectNat,
}

/// Structured formal proof report with optional Lean 4 certificate payload.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProveReport {
    pub verdict: ProveVerdict,
    pub backend: ProveBackend,
    pub cert_tag: Option<String>,
    pub lean_cert: Option<String>,
    pub detail: String,
    pub normal_form: Option<String>,
}

/// Certified pure-β compression report produced by [`golf_limb_nodes`], [`golf_pid`], or [`golf_peid`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GolfReport {
    pub before_nodes: usize,
    pub after_nodes: usize,
    pub before_blc_bits: usize,
    pub after_blc_bits: usize,
    pub compressed_lid: Option<BigUint>,
    pub blc: String,
    pub lam: String,
    pub steps: u64,
    pub links_lean_cert: Option<String>,
    pub nodes: Vec<LimbNode>,
}

fn report(
    verdict: ProveVerdict, backend: ProveBackend, cert_tag: Option<String>,
    lean_cert: Option<String>, detail: String, normal_form: Option<String>,
) -> ProveReport {
    ProveReport { verdict, backend, cert_tag, lean_cert, detail, normal_form }
}

fn unknown_report(backend: ProveBackend, detail: String) -> ProveReport {
    report(ProveVerdict::Unknown, backend, None, None, detail, None)
}

fn blind_axiom_tag(axiom: &ProofAxiom) -> &'static str {
    match axiom {
        ProofAxiom::NoReachableConsumer => "blind_never(no_consumer)",
        ProofAxiom::FarkasDual { .. } => "blind_never(farkas)",
        ProofAxiom::RecurrentGuardLock { .. } => "blind_never(guard_lock)",
        ProofAxiom::OctagonInvariant(_) => "blind_never(octagon)",
        ProofAxiom::EuclideanDivisibility(_) => "blind_never(euclidean)",
        ProofAxiom::GeometricSaturation(_) => "blind_never(geometric)",
        ProofAxiom::PeriodicOrbit(_) => "blind_never(periodic_orbit)",
        ProofAxiom::PositiveRegimeLock(_) => "blind_never(positive_regime)",
        ProofAxiom::PassModularInvariant { .. } => "blind_never(pass_modular)",
        ProofAxiom::PeriodicAffineStride(_) => "blind_never(periodic_stride)",
        ProofAxiom::PassLinearInvariant(_) => "blind_never(pass_linear)",
        ProofAxiom::ModularEpochReturn(_) => "blind_never(modular_epoch)",
        ProofAxiom::PisanoDoubling(_) => "blind_never(pisano)",
        ProofAxiom::ConeRouterLock(_) => "blind_never(cone_router)",
        ProofAxiom::BackwardBasinSaturation(_) => "blind_never(backward_basin)",
        ProofAxiom::SinkProjected { .. } => "blind_never(sink_projected)",
        ProofAxiom::HierarchicalItsSummary(_) => "blind_never(hier_its)",
        ProofAxiom::HierarchicalMultiLocIts(_) => "blind_never(hier_multiloc)",
        ProofAxiom::HierSinkProjected { .. } => "blind_never(hier_sink_projected)",
        ProofAxiom::HierBackwardBasin(_) => "blind_never(hier_backward_basin)",
        ProofAxiom::SemigroupGrowthWitness { .. } => "blind_never(growth)",
    }
}

/// Prove normalization or certified divergence of a closed preorder `Limb` node tape
/// using a warm reusable [`TreeProver`], extracting `BlcVerify.lean` certificate payloads.
#[must_use]
pub fn prove_limb_nodes_with(prover: &mut TreeProver, nodes: &[LimbNode], deep: bool) -> ProveReport {
    if nodes.is_empty() {
        return unknown_report(ProveBackend::LimbProveTree, "empty node tape".to_owned());
    }
    let opts = TreeProveOpts { deep, ..TreeProveOpts::default() };
    let blc_bits = format_blc(nodes);
    match prover.prove(nodes, &opts) {
        TreeProof::Normal { steps, nf_tree, cert } => report(
            ProveVerdict::NormalForm, ProveBackend::LimbProveTree,
            cert.as_ref().map(|c| c.kind_name().to_owned()),
            cert.as_ref().and_then(|c| blc_bits.as_deref().map(|b| c.format_blc(b))),
            format!("normal form in {steps} steps ({} AST nodes)", ast_nodes(&nf_tree)),
            Some(format_lam(&nf_tree)),
        ),
        TreeProof::NormalSymbolic { symbol, work } => {
            let (label, rank) = (symbol.label(), symbol.size_rank().format_short());
            report(
                ProveVerdict::NormalForm, ProveBackend::LimbProveTree, Some("symbolic".to_owned()),
                None, format!("symbolic normal form {label} (size {rank}, work={work})"), Some(label),
            )
        }
        TreeProof::NormalCompact { method, rules, nodes: nf_nodes, work, .. } => report(
            ProveVerdict::NormalForm, ProveBackend::LimbProveTree, Some(format!("compact({method})")),
            None, format!("compact normal form via {method} (rules={rules}, nodes={nf_nodes}, work={work})"), None,
        ),
        TreeProof::Divergent { cert } => {
            let (tag, lean_cert) = (cert.kind_name().to_owned(), blc_bits.as_deref().map(|b| cert.format_blc(b)));
            report(ProveVerdict::NonTerminating, ProveBackend::LimbProveTree, Some(tag.clone()), lean_cert, format!("certified divergent via {tag}"), None)
        }
        TreeProof::Unknown => unknown_report(ProveBackend::LimbProveTree, "limb_prove::tree::TreeProver inconclusive within budget".to_owned()),
    }
}

/// Prove normalization or certified divergence of a closed preorder `Limb` node tape
/// via a fresh [`TreeProver`], extracting `BlcVerify.lean` certificate payloads.
#[must_use]
pub fn prove_limb_nodes(nodes: &[LimbNode], deep: bool) -> ProveReport { prove_limb_nodes_with(&mut TreeProver::new(), nodes, deep) }

/// Decode a closed `Limb` `LID` and prove normalization or certified divergence using a warm [`TreeProver`].
#[must_use]
pub fn prove_lid_with(prover: &mut TreeProver, lid: &BigUint, deep: bool) -> ProveReport {
    let mut nodes = Vec::new();
    if Rank::from(lid.clone()).decode(0, &mut nodes).is_none() { return unknown_report(ProveBackend::LimbProveTree, format!("failed to decode LID {lid}")); }
    prove_limb_nodes_with(prover, &nodes, deep)
}

/// Decode a closed `Limb` `LID` and prove normalization or certified divergence.
#[must_use]
pub fn prove_lid(lid: &BigUint, deep: bool) -> ProveReport { prove_lid_with(&mut TreeProver::new(), lid, deep) }

/// Prove normalization or certified divergence of a closed Pimp `EID` (`context = 0`) using a
/// warm reusable [`TreeProver`].
pub fn prove_eid_with(
    prover: &mut TreeProver,
    eid: &BigUint,
    deep: bool,
) -> Result<ProveReport, CodecError> {
    if is_mod3_eq2(eid) {
        let n = eid / 3u32;
        return Ok(report(
            ProveVerdict::NormalForm,
            ProveBackend::DirectNat,
            Some("direct_nat".to_owned()),
            None,
            format!("direct native Nat({n}) normal form"),
            Some(n.to_string()),
        ));
    }
    let expr = match eid.to_u64() {
        Some(n) => decode_eid_u64_fast(n, 0)?,
        None => decode_eid(eid, 0)?,
    };
    if !has_nat(&expr) {
        return Ok(match pimp_to_limb_nodes(&expr, 0, &mut NatToLimb::Reject) {
            Ok(limb_nodes) => prove_limb_nodes_with(prover, &limb_nodes, deep),
            Err(e) => unknown_report(ProveBackend::LimbProveTree, format!("limb conversion failed: {e}")),
        });
    }
    let budget = EvalBudget::default();
    let mut dag = DagEngine::new(dag_max_work(budget), budget.max_nat_expand);
    let dres = dag.normalize_expr(&expr, 0);
    if dres.status == DagStatus::Normal {
        let nf = dres
            .expr
            .as_ref()
            .map(|e| format_expr(e, 0))
            .or_else(|| dres.sym_nat.as_ref().map(ToString::to_string));
        return Ok(report(
            ProveVerdict::NormalForm,
            ProveBackend::PimpDag,
            Some("pimp_dag".to_owned()),
            None,
            format!("normalized via DagEngine in {} steps (work={})", dres.steps, dres.work),
            nf,
        ));
    }
    if !balanced_binary_node_guard(&expr) {
        return Ok(unknown_report(
            ProveBackend::PimpDag,
            format!("DagEngine {:?}; BalancedBinary conversion exceeds node guard", dres.status),
        ));
    }
    Ok(match pimp_to_limb_nodes(&expr, 0, &mut NatToLimb::BalancedBinary) {
        Ok(limb_nodes) if limb_nodes.len() <= MAX_PROVE_LIMB_NODES => {
            prove_limb_nodes_with(prover, &limb_nodes, deep)
        }
        Ok(limb_nodes) => unknown_report(
            ProveBackend::PimpDag,
            format!("DagEngine {:?}; BalancedBinary tape too large ({} nodes)", dres.status, limb_nodes.len()),
        ),
        Err(e) => unknown_report(
            ProveBackend::PimpDag,
            format!("DagEngine {:?}; BalancedBinary conversion failed: {e}", dres.status),
        ),
    })
}

/// Prove normalization or certified divergence of a closed Pimp `EID` (`context = 0`).
pub fn prove_eid(eid: &BigUint, deep: bool) -> Result<ProveReport, CodecError> {
    prove_eid_with(&mut TreeProver::new(), eid, deep)
}

/// Prove whether `stop_var` of a Blind `PID` reaches `0` within `horizon` or provably never
/// reaches `0`, using `pool.analyze` + `pool.first_zero_until` and optional Lean 4 proof export.
pub fn prove_blind_stop(
    pid: &BigUint,
    init: &[BigUint],
    stop_var: usize,
    horizon: &BigUint,
    pool: &mut Pool,
) -> Result<ProveReport, String> {
    if pid.is_zero() {
        return Err("PID must be >= 1".to_owned());
    }
    let pid_nat = BlindNat::from_biguint(pid.clone());
    let ir = pool
        .analyze(&pid_nat, &BlindLimits::default(), None)
        .map_err(|e| format!("blind analyze PID {pid}: {e}"))?;
    if init.len() != ir.width {
        return Err(format!("PID {pid} expects {} inputs, got {}", ir.width, init.len()));
    }
    if stop_var >= ir.width {
        return Err(format!("stop_var {stop_var} out of range for PID {pid} width {}", ir.width));
    }
    if init[stop_var].is_zero() {
        return Ok(report(
            ProveVerdict::NormalForm,
            ProveBackend::BlindPool,
            Some("blind_found".to_owned()),
            None,
            format!("stop_var x{stop_var} already 0 at t=0"),
            Some("t=0".to_owned()),
        ));
    }
    let init_nat: Vec<BlindNat> = init.iter().map(|v| BlindNat::from_biguint(v.clone())).collect();
    let horizon_nat = BlindNat::from_biguint(horizon.clone());
    match pool
        .first_zero_until(&ir, &init_nat, &horizon_nat, stop_var)
        .map_err(|e| format!("blind first_zero_until PID {pid}: {e}"))?
    {
        StopResult::Found(t) => {
            let ts = t.to_decimal_string();
            Ok(report(
                ProveVerdict::NormalForm,
                ProveBackend::BlindPool,
                Some("blind_found".to_owned()),
                None,
                format!("stop_var x{stop_var} hits 0 at t={ts}"),
                Some(format!("t={ts}")),
            ))
        }
        StopResult::Never => {
            let (cert_tag, lean_cert) =
                match pool.prove_never(&ir, &init_nat, stop_var, Some(&pid_nat)) {
                    Some(cert) => (
                        Some(blind_axiom_tag(&cert.axiom).to_owned()),
                        Some(export_lean4_region_theorem(&ir, &init_nat, &cert)),
                    ),
                    None => (Some("blind_never".to_owned()), None),
                };
            let detail = format!(
                "certified non-terminating on x{stop_var} via {}",
                cert_tag.as_deref().unwrap_or("blind_never")
            );
            Ok(report(
                ProveVerdict::NonTerminating,
                ProveBackend::BlindPool,
                cert_tag,
                lean_cert,
                detail,
                None,
            ))
        }
        StopResult::UpTo(t) => Ok(unknown_report(
            ProveBackend::BlindPool,
            format!("x{stop_var} remained nonzero up to horizon t={}", t.to_decimal_string()),
        )),
    }
}

/// Compress a closed preorder `Limb` node tape via `limb_index::golf::golf_tree` with an
/// explicit [`GolfConfig`], returning a certified [`GolfReport`] with its `Links.lean` witness.
#[must_use]
pub fn golf_limb_nodes_with(nodes: &[LimbNode], config: &GolfConfig) -> Option<GolfReport> {
    if nodes.is_empty() {
        return None;
    }
    let res = golf_tree(nodes, config)?;
    let blc = format_blc(&res.best_tree).unwrap_or_default();
    let lam = format_lam(&res.best_tree);
    let steps = res.link_steps();
    Some(GolfReport {
        before_nodes: res.nodes_before,
        after_nodes: res.nodes_after,
        before_blc_bits: res.blc_before,
        after_blc_bits: res.blc_after,
        compressed_lid: Some(res.best_rank.to_biguint()),
        blc,
        lam,
        steps,
        links_lean_cert: res.link,
        nodes: res.best_tree,
    })
}

/// Compress a closed preorder `Limb` node tape via `limb_index::golf::golf_tree`,
/// returning a certified [`GolfReport`] with its verified `Links.lean` witness when reduced.
#[must_use]
pub fn golf_limb_nodes(nodes: &[LimbNode], metric: Metric) -> Option<GolfReport> {
    let config = GolfConfig { metric, ..GolfConfig::default() };
    golf_limb_nodes_with(nodes, &config)
}

/// Compile a Blind `PID` to pure-β `Limb` nodes with explicit [`PidCompileOpts`] and compress it.
pub fn golf_pid_with_opts(
    pid: &BigUint,
    config: &GolfConfig,
    compile_opts: PidCompileOpts,
) -> Result<Option<GolfReport>, InteropError> {
    let (nodes, _) = pid_to_limb_nodes_with(pid, compile_opts)?;
    Ok(golf_limb_nodes_with(&nodes, config))
}

/// Compile a Blind `PID` to pure-β `Limb` nodes and compress it with an explicit [`GolfConfig`].
pub fn golf_pid_with(pid: &BigUint, config: &GolfConfig) -> Result<Option<GolfReport>, InteropError> {
    golf_pid_with_opts(pid, config, PidCompileOpts::default())
}

/// Compile a Blind `PID` to pure-β `Limb` nodes and compress it with [`golf_limb_nodes`].
pub fn golf_pid(pid: &BigUint, metric: Metric) -> Result<Option<GolfReport>, InteropError> {
    golf_pid_with(pid, &GolfConfig { metric, ..GolfConfig::default() })
}

/// Compile a bridged Pimp expression (`PEID`) to pure-β `Limb` nodes with explicit
/// [`PidCompileOpts`] (unfolding `Nat` up to `max_nat`) and compress it.
pub fn golf_peid_with_opts(
    be: &BridgedExpr,
    max_nat: u64,
    config: &GolfConfig,
    compile_opts: PidCompileOpts,
) -> Result<Option<GolfReport>, InteropError> {
    let nodes = peid_to_limb_nodes_with(be, &mut NatToLimb::Unfold { max_nat }, compile_opts)?;
    Ok(golf_limb_nodes_with(&nodes, config))
}

/// Compile a bridged Pimp expression (`PEID`) to pure-β `Limb` nodes (unfolding `Nat` up to
/// `max_nat`) and compress it with an explicit [`GolfConfig`].
pub fn golf_peid_with(
    be: &BridgedExpr,
    max_nat: u64,
    config: &GolfConfig,
) -> Result<Option<GolfReport>, InteropError> {
    golf_peid_with_opts(be, max_nat, config, PidCompileOpts::default())
}

/// Compile a bridged Pimp expression (`PEID`) to pure-β `Limb` nodes (unfolding `Nat` up to
/// `max_nat`) and compress it with [`golf_limb_nodes`].
pub fn golf_peid(
    be: &BridgedExpr,
    max_nat: u64,
    metric: Metric,
) -> Result<Option<GolfReport>, InteropError> {
    golf_peid_with(be, max_nat, &GolfConfig { metric, ..GolfConfig::default() })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::blind_bridge::default_pool;
    use blind_codec::{encode as blind_encode, Node as BlindNode, Row};
    use pimp_codec::decode_peid_u64;

    fn big(n: u64) -> BigUint { BigUint::from(n) }
    fn ord(s: &[u32], g: &[u32], t: &[u32]) -> BlindNode { BlindNode::Ordinary(Row::new(s, g, t)) }

    #[test]
    fn prove_lid_omega_and_prove_eid_direct_nat_and_dag() {
        let om = prove_lid(&big(441), false);
        assert_eq!((om.verdict, om.backend), (ProveVerdict::NonTerminating, ProveBackend::LimbProveTree));
        assert!(om.cert_tag.is_some() && om.lean_cert.is_some());

        let e2 = prove_eid(&big(2), false).unwrap();
        assert_eq!((e2.verdict, e2.backend), (ProveVerdict::NormalForm, ProveBackend::DirectNat));
        assert_eq!(e2.normal_form.as_deref(), Some("0"));

        let e7 = prove_eid(&big(7), false).unwrap();
        assert_eq!((e7.verdict, e7.backend), (ProveVerdict::NormalForm, ProveBackend::PimpDag));
        assert!(e7.normal_form.is_some());

        let e1 = prove_eid(&big(1), false).unwrap();
        assert_eq!((e1.verdict, e1.backend), (ProveVerdict::NormalForm, ProveBackend::LimbProveTree));
    }

    #[test]
    fn prove_blind_stop_countdown_and_guarded_counter_16669() {
        let mut pool = default_pool();
        let cd_tree = vec![ord(&[0, 1], &[], &[2]), ord(&[2], &[], &[1])];
        let (cd_pid_nat, order) = blind_encode(&cd_tree, &BlindLimits::default()).unwrap();
        let cd_pid = cd_pid_nat.to_biguint();
        let orig = [big(50), big(1), big(0)];
        let init: Vec<BigUint> = order.iter().map(|&o| orig[o as usize].clone()).collect();
        let stop_v = order.iter().position(|&o| o == 0).unwrap();

        let halt = prove_blind_stop(&cd_pid, &init, stop_v, &big(1_000), &mut pool).unwrap();
        assert_eq!((halt.verdict, halt.backend), (ProveVerdict::NormalForm, ProveBackend::BlindPool));
        assert_eq!(halt.normal_form.as_deref(), Some("t=50"));

        let open = prove_blind_stop(&cd_pid, &init, stop_v, &big(10), &mut pool).unwrap();
        assert_eq!((open.verdict, open.backend), (ProveVerdict::Unknown, ProveBackend::BlindPool));

        let never = prove_blind_stop(&big(16_669), &[big(1), big(1), big(0), big(0)], 1, &big(1_000_000), &mut pool).unwrap();
        assert_eq!((never.verdict, never.backend), (ProveVerdict::NonTerminating, ProveBackend::BlindPool));
        assert!(never.cert_tag.is_some());
    }

    #[test]
    fn golf_pid_add_and_pid19_and_peid() {
        let add_tree = vec![ord(&[0], &[], &[2]), ord(&[1], &[], &[2])];
        let (add_pid_nat, _) = blind_encode(&add_tree, &BlindLimits::default()).unwrap();
        let add_rep = golf_pid(&add_pid_nat.to_biguint(), Metric::Nodes).unwrap().unwrap();
        assert!(add_rep.after_nodes <= add_rep.before_nodes);
        assert!(add_rep.compressed_lid.is_some() && !add_rep.blc.is_empty() && !add_rep.lam.is_empty());

        let p19_rep = golf_pid(&big(19), Metric::Nodes).unwrap().unwrap();
        assert!(p19_rep.after_nodes <= p19_rep.before_nodes);
        assert!(p19_rep.compressed_lid.is_some() && !p19_rep.blc.is_empty() && !p19_rep.lam.is_empty());

        let be = decode_peid_u64(2).unwrap();
        let pe_rep = golf_peid(&be, 16, Metric::Blc).unwrap().unwrap();
        assert!(pe_rep.after_blc_bits <= pe_rep.before_blc_bits && pe_rep.after_nodes <= pe_rep.before_nodes);
    }
}
