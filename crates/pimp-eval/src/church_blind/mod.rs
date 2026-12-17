//! Native Option-A pure-β compiled-PID -> `Blind::Pool` accelerator.
//!
//! Directly recognizes `pimp-codec::pid_compile` Church CPS `limb_codec::Node` tapes
//! (helpers, linear sums, `Sub`/`Min`, conditionals, and bounded `Call` loops) applied to
//! strict pure-β Church numeral inputs and evaluates them on a shared `&mut blind_core::Pool`.
//! Zero floats (`0` floats). `wasm32`-clean.

mod cursor;
mod recognize;
mod synth;

pub use recognize::{recognize_compiled_pid, CompiledPid};

use blind_bigint::Nat as BlindNat;
use blind_core::Pool;
use cursor::{
    build_applied_continuation, build_cps_tuple, decode_church_at, encode_church_bounded,
    match_projection_at, unwrap_bridged, TermRef,
};
use limb_codec::prelude::is_valid_closed;
use limb_codec::{Limits, Node as LimbNode, Status};
use limb_eval::Engine;
use num_bigint::BigUint;
use num_traits::Zero;
use recognize::recognize_compiled_pid_at;
use std::collections::HashMap;
use std::sync::Arc;

/// Default upper bound on materialized unary Church normal-form nodes.
pub const DEFAULT_CHURCH_MAX_NODES: u64 = 65_536;
const MAX_NESTED_NAT_DEPTH: usize = 32;

/// Accelerated evaluation result produced by [`try_eval_compiled_church`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChurchBlindResult {
    /// Exact output register values (single element when projected, full width for CPS tuple).
    pub outputs: Vec<BigUint>,
    /// Projected register index when top-level continuation was `λx_0..x_{w-1}. x_j`.
    pub projected: Option<usize>,
    /// Exact logical tick count evaluated via `blind_core::Pool::evaluate`.
    pub ticks: BigUint,
    /// Optional pure-β normal-form `limb_codec::Node` tape when within `max_nodes`.
    pub nodes: Option<Vec<LimbNode>>,
}

/// Evaluate a recognized [`CompiledPid`] for `ticks` iterations on `inputs` via `Pool::evaluate`.
pub fn try_eval_compiled_pid(
    pid: &CompiledPid, inputs: &[BigUint], ticks: &BigUint, pool: &mut Pool,
) -> Option<Vec<BigUint>> {
    if inputs.len() != pid.width { return None; }
    let budget = pool.config().bit_budget;
    budget.check_value_bits(ticks.bits()).ok()?;
    for v in inputs { budget.check_value_bits(v.bits()).ok()?; }
    if ticks.is_zero() { return Some(inputs.to_vec()); }
    let ir_in: Vec<BlindNat> = pid.ir_to_reg.iter().map(|&reg| {
        if reg < pid.width { BlindNat::from_biguint(inputs[reg].clone()) } else { BlindNat::ZERO }
    }).collect();
    let res = pool.evaluate(&pid.ir, &ir_in, &BlindNat::from_biguint(ticks.clone()), None).ok()?;
    let mut out = inputs.to_vec();
    for (k, val) in res.values.into_iter().enumerate() {
        let reg = pid.ir_to_reg[k];
        if reg < pid.width { out[reg] = val.to_biguint(); }
    }
    Some(out)
}

struct EvalCtx<'a> {
    pool: &'a mut Pool,
    cache: HashMap<Vec<LimbNode>, Arc<CompiledPid>>,
}

impl EvalCtx<'_> {
    fn resolve_closed_pid(&mut self, closed: Vec<LimbNode>) -> Option<Arc<CompiledPid>> {
        if let Some(hit) = self.cache.get(&closed) { return Some(Arc::clone(hit)); }
        let parsed = Arc::new(recognize_compiled_pid_at(&closed, TermRef::root(), 0)?);
        self.cache.insert(closed, Arc::clone(&parsed));
        Some(parsed)
    }

    fn resolve_pid_ref(
        &mut self, ns: &[LimbNode], r: TermRef, depth: u64, pid_env: &[Option<Arc<CompiledPid>>],
    ) -> Option<Arc<CompiledPid>> {
        if let Some(v) = r.as_var(ns) {
            return pid_env.get(usize::try_from(v).ok()?)?.as_ref().map(Arc::clone);
        }
        self.resolve_closed_pid(r.extract_closed_at(ns, depth)?)
    }

    fn eval_nat_arg(
        &mut self, ns: &[LimbNode], r: TermRef, depth: u64,
        pid_env: &[Option<Arc<CompiledPid>>], nest: usize,
    ) -> Option<BigUint> {
        if let Some(n) = decode_church_at(ns, r, depth) {
            self.pool.config().bit_budget.check_value_bits(n.bits()).ok()?;
            return Some(n);
        }
        if nest >= MAX_NESTED_NAT_DEPTH { return None; }
        let (outputs, cont_opt, _) = self.eval_pid_call(ns, r, depth, pid_env, nest + 1)?;
        let j = match_projection_at(ns, cont_opt?, outputs.len(), depth)?;
        Some(outputs[j].clone())
    }

    fn eval_pid_call(
        &mut self, ns: &[LimbNode], expr: TermRef, depth: u64,
        pid_env: &[Option<Arc<CompiledPid>>], nest: usize,
    ) -> Option<(Vec<BigUint>, Option<TermRef>, BigUint)> {
        let (head, args) = expr.unroll_apps(ns);
        if args.is_empty() { return None; }
        if args.len() == 2 || args.len() == 3 {
            if let Some(res) = self.try_eval_multitick(ns, head, &args, depth, pid_env, nest) { return Some(res); }
        }
        let (pid, call_args) = if let Some(pid) = self.resolve_pid_ref(ns, head, depth, pid_env) {
            (pid, &args[..])
        } else if args.len() >= 2 && head.rem_k(ns).is_some_and(|k| k >= 1) {
            let pid_app = expr.nth_left_app(ns, args.len() - 1)?;
            (self.resolve_pid_ref(ns, pid_app, depth, pid_env)?, &args[1..])
        } else {
            return None;
        };
        if call_args.len() != pid.width && call_args.len() != pid.width + 1 { return None; }
        let mut inputs = Vec::with_capacity(pid.width);
        for &arg in &call_args[..pid.width] {
            inputs.push(self.eval_nat_arg(ns, arg, depth, pid_env, nest)?);
        }
        let one = BigUint::from(1u8);
        let outputs = try_eval_compiled_pid(&pid, &inputs, &one, self.pool)?;
        Some((outputs, call_args.get(pid.width).copied(), one))
    }

    fn try_eval_multitick(
        &mut self, ns: &[LimbNode], head: TermRef, args: &[TermRef], depth: u64,
        pid_env: &[Option<Arc<CompiledPid>>], nest: usize,
    ) -> Option<(Vec<BigUint>, Option<TermRef>, BigUint)> {
        let (step_ref, init_ref) = (args[0], args[1]);
        if step_ref.rem_k(ns)? != 1 || init_ref.rem_k(ns)? != 1 { return None; }
        let (s_ref, p_ref) = step_ref.peel_lam(ns)?.as_app(ns)?;
        if s_ref.as_var(ns) != Some(depth) { return None; }
        let inner_d = depth.checked_add(1)?;
        let pid = self.resolve_pid_ref(ns, p_ref, inner_d, pid_env)?;
        let (k_ref, init_args) = init_ref.peel_lam(ns)?.unroll_apps(ns);
        if k_ref.as_var(ns) != Some(depth) || init_args.len() != pid.width { return None; }
        let ticks = self.eval_nat_arg(ns, head, depth, pid_env, nest)?;
        let mut inputs = Vec::with_capacity(pid.width);
        for &ia in &init_args { inputs.push(self.eval_nat_arg(ns, ia, inner_d, pid_env, nest)?); }
        let outputs = try_eval_compiled_pid(&pid, &inputs, &ticks, self.pool)?;
        Some((outputs, args.get(2).copied(), ticks))
    }

    fn try_eval_term(
        &mut self, ns: &[LimbNode], expr: TermRef, depth: u64,
        pid_env: &[Option<Arc<CompiledPid>>], max_nodes: u64,
    ) -> Option<ChurchBlindResult> {
        let (outputs, cont_opt, ticks) = self.eval_pid_call(ns, expr, depth, pid_env, 0)?;
        match cont_opt {
            Some(k_ref) => {
                if let Some(j) = match_projection_at(ns, k_ref, outputs.len(), depth) {
                    let val = outputs[j].clone();
                    let nodes = encode_church_bounded(&val, max_nodes);
                    return Some(ChurchBlindResult { outputs: vec![val], projected: Some(j), ticks, nodes });
                }
                let k_closed = k_ref.extract_closed_at(ns, depth)?;
                let applied = build_applied_continuation(&k_closed, &outputs, max_nodes)?;
                let mut out = Vec::new();
                let limits = Limits { context: 0, steps: 100_000, nodes: max_nodes };
                let (status, _) = Engine::default().normalize_tree(&applied, limits, &mut out)?;
                if status != Status::Normal { return None; }
                let outs = decode_church_at(&out, TermRef::root(), 0).map_or(outputs, |n| vec![n]);
                Some(ChurchBlindResult { outputs: outs, projected: None, ticks, nodes: Some(out) })
            }
            None => {
                let nodes = build_cps_tuple(&outputs, max_nodes);
                Some(ChurchBlindResult { outputs, projected: None, ticks, nodes })
            }
        }
    }
}

/// Recognize and accelerate a closed pure-β compiled-PID Church CPS `limb_codec::Node` tape
/// on a shared `&mut blind_core::Pool` with an explicit `max_nodes` materialization cap.
pub fn try_eval_compiled_church_with_limits(
    nodes: &[LimbNode], pool: &mut Pool, max_nodes: u64,
) -> Option<ChurchBlindResult> {
    if !is_valid_closed(nodes) { return None; }
    let mut ctx = EvalCtx { pool, cache: HashMap::new() };
    if let Some(res) = ctx.try_eval_term(nodes, TermRef::root(), 0, &[], max_nodes) {
        return Some(res);
    }
    let (body, pid_refs) = unwrap_bridged(nodes)?;
    let p = u64::try_from(pid_refs.len()).ok()?;
    let (mut pid_env, mut any_pid) = (Vec::with_capacity(pid_refs.len()), false);
    for r in pid_refs {
        let resolved = r.extract_closed_at(nodes, 0).and_then(|c| ctx.resolve_closed_pid(c));
        any_pid |= resolved.is_some();
        pid_env.push(resolved);
    }
    any_pid.then(|| ctx.try_eval_term(nodes, body, p, &pid_env, max_nodes)).flatten()
}

/// Recognize and accelerate a closed pure-β compiled-PID Church CPS `limb_codec::Node` tape
/// on a shared `&mut blind_core::Pool`.
pub fn try_eval_compiled_church(nodes: &[LimbNode], pool: &mut Pool) -> Option<ChurchBlindResult> {
    try_eval_compiled_church_with_limits(nodes, pool, DEFAULT_CHURCH_MAX_NODES)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::blind_bridge::default_pool;
    use blind_codec::{encode as blind_encode, Limits as BlindLimits, Node as BNode, Row};
    use pimp_codec::{peid_to_limb_nodes, pid_to_limb_nodes, BridgedExpr, Expr, NatToLimb, Node, NodeKind};

    fn ord(s: &[u32], g: &[u32], t: &[u32]) -> BNode { BNode::Ordinary(Row::new(s, g, t)) }
    fn call(t: u32, g: &[u32], body: Vec<BNode>) -> BNode { BNode::Call { header: Row::new(&[t][..], g, &[][..]), body } }
    fn big(n: u64) -> BigUint { BigUint::from(n) }

    fn encode_pid(nodes: &[BNode]) -> (BigUint, Vec<u32>) {
        let (p, order) = blind_encode(nodes, &BlindLimits::default()).unwrap();
        (p.to_biguint(), order)
    }

    fn build_single_call_tape(pid: &BigUint, args: &[u64], proj: usize) -> Vec<LimbNode> {
        let w = args.len();
        let mut nodes = Vec::new();
        // ((P arg0 ... arg_{w-1}) (λx0..x_{w-1}. x_proj))
        for _ in 0..=w { nodes.push(Node { k: 0, kind: NodeKind::App { right: 0 } }); }
        nodes.push(Node { k: 0, kind: NodeKind::Var(0) });
        for (i, &a) in args.iter().enumerate() {
            let off = nodes.len();
            nodes[w - i].kind = NodeKind::App { right: off };
            nodes.push(Node { k: 0, kind: NodeKind::Nat(big(a)) });
        }
        let proj_off = nodes.len();
        nodes[0].kind = NodeKind::App { right: proj_off };
        nodes.push(Node { k: w as u64, kind: NodeKind::Var(1 + proj as u64) });
        let be = BridgedExpr { pids: vec![pid.clone()], expr: Expr { nodes } };
        peid_to_limb_nodes(&be, &mut NatToLimb::Unfold { max_nat: 4096 }).unwrap()
    }

    fn build_multitick_tape(pid: &BigUint, ticks: u64, inits: &[u64], proj: usize) -> Vec<LimbNode> {
        let w = inits.len();
        // (((ticks (λs. s P0)) (λk. k i0 ... i_{w-1})) (λx0..x_{w-1}. x_proj))
        let mut nodes = vec![
            Node { k: 0, kind: NodeKind::App { right: 0 } }, // 0: (_ proj)
            Node { k: 0, kind: NodeKind::App { right: 0 } }, // 1: (_ init)
            Node { k: 0, kind: NodeKind::App { right: 4 } }, // 2: (ticks step)
            Node { k: 0, kind: NodeKind::Nat(big(ticks)) },  // 3: ticks
            Node { k: 1, kind: NodeKind::App { right: 6 } }, // 4: λs. s P0
            Node { k: 0, kind: NodeKind::Var(1) },           // 5: s
            Node { k: 0, kind: NodeKind::Var(0) },           // 6: P0
        ];
        let init_off = nodes.len();
        nodes[1].kind = NodeKind::App { right: init_off };
        for i in 0..w { nodes.push(Node { k: u64::from(i == 0), kind: NodeKind::App { right: 0 } }); }
        nodes.push(Node { k: 0, kind: NodeKind::Var(1) });
        for (i, &val) in inits.iter().enumerate() {
            let off = nodes.len();
            nodes[init_off + w - 1 - i].kind = NodeKind::App { right: off };
            nodes.push(Node { k: 0, kind: NodeKind::Nat(big(val)) });
        }
        let proj_off = nodes.len();
        nodes[0].kind = NodeKind::App { right: proj_off };
        nodes.push(Node { k: w as u64, kind: NodeKind::Var(1 + proj as u64) });
        let be = BridgedExpr { pids: vec![pid.clone()], expr: Expr { nodes } };
        peid_to_limb_nodes(&be, &mut NatToLimb::Unfold { max_nat: 4096 }).unwrap()
    }

    fn eval_limb_exact(tape: &[LimbNode]) -> Vec<LimbNode> {
        let mut out = Vec::new();
        let (st, _) = Engine::default().normalize_tree(tape, Limits { context: 0, steps: 200_000, nodes: 65_536 }, &mut out).unwrap();
        assert_eq!(st, Status::Normal);
        out
    }

    #[test]
    fn compiled_church_add_sub_mul_fib_parity_with_limb() {
        let mut pool = default_pool();
        // 1. $add: (0||2), (1||2)
        let (add_pid, add_ord) = encode_pid(&[ord(&[0], &[], &[2]), ord(&[1], &[], &[2])]);
        let (add_raw, _) = pid_to_limb_nodes(&add_pid).unwrap();
        assert!(recognize_compiled_pid(&add_raw).is_some());
        let add_args: Vec<u64> = add_ord.iter().map(|&o| [7u64, 5, 0][o as usize]).collect();
        let add_out = add_ord.iter().position(|&o| o == 2).unwrap();
        let add_tape = build_single_call_tape(&add_pid, &add_args, add_out);
        let add_res = try_eval_compiled_church(&add_tape, &mut pool).unwrap();
        assert_eq!(add_res.outputs, vec![big(12)]);
        assert_eq!(add_res.nodes.as_deref(), Some(eval_limb_exact(&add_tape).as_slice()));

        // 2. $sub: (0, 1||) -> reg 0 = max(a - b, 0)
        let (sub_pid, sub_ord) = encode_pid(&[ord(&[0, 1], &[], &[])]);
        let sub_args: Vec<u64> = sub_ord.iter().map(|&o| [11u64, 4][o as usize]).collect();
        let sub_out = sub_ord.iter().position(|&o| o == 0).unwrap();
        let sub_tape = build_single_call_tape(&sub_pid, &sub_args, sub_out);
        let sub_res = try_eval_compiled_church(&sub_tape, &mut pool).unwrap();
        assert_eq!(sub_res.outputs, vec![big(7)]);
        assert_eq!(sub_res.nodes.as_deref(), Some(eval_limb_exact(&sub_tape).as_slice()));

        // 3. $mul: [0 (1||2, 3) (3||1)]
        let (mul_pid, mul_ord) = encode_pid(&[call(0, &[], vec![ord(&[1], &[], &[2, 3]), ord(&[3], &[], &[1])])]);
        let mul_args: Vec<u64> = mul_ord.iter().map(|&o| [6u64, 7, 0, 0][o as usize]).collect();
        let mul_out = mul_ord.iter().position(|&o| o == 2).unwrap();
        let mul_tape = build_single_call_tape(&mul_pid, &mul_args, mul_out);
        let mul_res = try_eval_compiled_church(&mul_tape, &mut pool).unwrap();
        assert_eq!(mul_res.outputs, vec![big(42)]);
        assert_eq!(mul_res.nodes.as_deref(), Some(eval_limb_exact(&mul_tape).as_slice()));

        // 4. $fib multi-tick: (0||2); (1||0, 2); (2||1) — exact parity for fib(10)=55 AND fib(50)=12586269025!
        let (fib_pid, fib_ord) = encode_pid(&[ord(&[0], &[], &[2]), ord(&[1], &[], &[0, 2]), ord(&[2], &[], &[1])]);
        let fib_in: Vec<u64> = fib_ord.iter().map(|&o| [0u64, 1, 0][o as usize]).collect();
        let fib_out = fib_ord.iter().position(|&o| o == 0).unwrap();
        let fib10_tape = build_multitick_tape(&fib_pid, 10, &fib_in, fib_out);
        let fib10_res = try_eval_compiled_church(&fib10_tape, &mut pool).unwrap();
        assert_eq!((fib10_res.outputs, fib10_res.ticks), (vec![big(55)], big(10)));
        assert_eq!(fib10_res.nodes.as_deref(), Some(eval_limb_exact(&fib10_tape).as_slice()));

        let fib50_tape = build_multitick_tape(&fib_pid, 50, &fib_in, fib_out);
        let fib50_res = try_eval_compiled_church(&fib50_tape, &mut pool).unwrap();
        assert_eq!((fib50_res.outputs, fib50_res.ticks), (vec![big(12_586_269_025)], big(50)));
        assert!(fib50_res.nodes.is_none()); // exceeds unary 65_536 node cap, yet exact BigUint succeeds!
    }
}
