//! Forward-symbolic pure-β recognizer for canonical `Blind` PIDs compiled to Church CPS
//! `limb_codec::Node` tapes (matching `pimp-codec::pid_compile`). Zero floats. `wasm32`-clean.

use super::cursor::{match_app2, match_helper, match_zero, Helper, TermRef};
use super::synth::{canonicalize_blind_nodes, CondArm, GuardCond, MatExpr, Synth};
use blind_codec::{Node as BlindNode, Row};
use blind_ir::{lower_tree, RegionIr};
use limb_codec::prelude::is_valid_closed;
use limb_codec::Node as LimbNode;
use std::collections::HashMap;
use std::sync::Arc;

const MAX_CALL_DEPTH: usize = 64;

/// A recognized canonical `Blind` PID compiled to pure-β Church CPS `limb_codec::Node` form.
#[derive(Clone, Debug)]
pub struct CompiledPid {
    pub width: usize,
    pub nodes: Vec<BlindNode>,
    pub ir: Arc<RegionIr>,
    pub ir_to_reg: Vec<usize>,
}

#[derive(Clone)]
enum SsaVal { Num(u32), Bool(GuardCond) }

fn call_body_ends_with_succ(ns: &[LimbNode], mut cur: TermRef, succ_lvl: u64) -> bool {
    loop {
        if cur.rem_k(ns) == Some(1) {
            return cur.peel_lam(ns).is_some_and(|body| {
                let (_, args) = body.unroll_apps(ns);
                args.last().and_then(|a| a.as_app(ns)).is_some_and(|(f, _)| f.as_var(ns) == Some(succ_lvl))
            });
        }
        if let Some((next, _)) = cur.peel_let(ns) {
            cur = next;
        } else if let Some((call_expr, cont)) = cur.as_app(ns) {
            let Some((_, _, init_ref)) = match_app2(ns, call_expr) else { return false };
            let Some(init_body) = init_ref.peel_lam(ns) else { return false };
            let (_, init_args) = init_body.unroll_apps(ns);
            let Ok(arity) = u64::try_from(init_args.len()) else { return false };
            let Some(next) = cont.peel_lams(ns, arity) else { return false };
            cur = next;
        } else {
            return false;
        }
    }
}

struct Recognizer<'a> {
    ns: &'a [LimbNode],
    helpers: [Option<u64>; 6],
    synth: Synth,
}

impl Recognizer<'_> {
    fn get_num(&self, env: &HashMap<u64, SsaVal>, lvl: u64) -> Option<u32> {
        match env.get(&lvl)? { SsaVal::Num(r) => Some(*r), SsaVal::Bool(_) => None }
    }

    fn match_mat(&self, r: TermRef, d: u64, env: &HashMap<u64, SsaVal>) -> Option<MatExpr> {
        if let Some(v) = r.as_var(self.ns) { return Some(MatExpr::Reg(self.get_num(env, v)?)); }
        if match_zero(self.ns, r, d) { return Some(MatExpr::Zero); }
        if r.rem_k(self.ns)? != 2 { return None; }
        let (f_lvl, x_lvl) = (d, d.checked_add(1)?);
        let (mut cur, mut regs) = (r.peel_lams(self.ns, 2)?, Vec::new());
        loop {
            if let Some((vf, rest)) = cur.as_app(self.ns) {
                let (v_ref, f_ref) = vf.as_app(self.ns)?;
                if f_ref.as_var(self.ns) != Some(f_lvl) { return None; }
                regs.push(self.get_num(env, v_ref.as_var(self.ns)?)?);
                cur = rest;
            } else {
                return (cur.as_var(self.ns) == Some(x_lvl) && regs.len() >= 2).then_some(MatExpr::Sum(regs));
            }
        }
    }

    fn match_arm(&self, r: TermRef, d: u64, env: &HashMap<u64, SsaVal>) -> Option<CondArm> {
        if match_zero(self.ns, r, d) { return Some(CondArm::Zero); }
        if let Some(v) = r.as_var(self.ns) { return Some(CondArm::Reg(self.get_num(env, v)?)); }
        let (f, a, b) = match_app2(self.ns, r)?;
        if f.as_var(self.ns) != Some(self.helpers[Helper::Add as usize]?) { return None; }
        Some(CondArm::Add(self.get_num(env, a.as_var(self.ns)?)?, self.get_num(env, b.as_var(self.ns)?)?))
    }

    fn match_sub(&self, r: TermRef) -> Option<(u64, u64)> {
        let (f, a, b) = match_app2(self.ns, r)?;
        if f.as_var(self.ns) != Some(self.helpers[Helper::Sub as usize]?) { return None; }
        Some((a.as_var(self.ns)?, b.as_var(self.ns)?))
    }

    fn match_is_pos(&self, r: TermRef, d: u64, env: &HashMap<u64, SsaVal>) -> Option<MatExpr> {
        let (f, arg) = r.as_app(self.ns)?;
        if f.as_var(self.ns) != Some(self.helpers[Helper::IsPos as usize]?) { return None; }
        self.match_mat(arg, d, env)
    }

    fn parse_let(
        &mut self, next_cur: TermRef, rhs: TermRef, d: u64,
        env: &mut HashMap<u64, SsaVal>, temps: &mut Vec<u32>, out: &mut Vec<BlindNode>,
    ) -> Option<(TermRef, u64)> {
        if let Some((v0, v1)) = self.match_sub(rhs) {
            let (r0, r1) = (self.get_num(env, v0)?, self.get_num(env, v1)?);
            if let Some((after_b, rhs_b)) = next_cur.peel_let(self.ns) {
                if self.match_sub(rhs_b) == Some((v1, v0)) {
                    let (ra, rb) = (self.synth.alloc()?, self.synth.alloc()?);
                    self.synth.copy_add(out, r0, ra)?;
                    self.synth.copy_add(out, r1, rb)?;
                    if let Some((after_m, rhs_m)) = after_b.peel_let(self.ns) {
                        if self.match_sub(rhs_m) == Some((v0, d)) {
                            let rm = self.synth.alloc()?;
                            Synth::ord(out, &[ra, rb], &[], &[rm]);
                            env.extend([(d, SsaVal::Num(ra)), (d + 1, SsaVal::Num(rb)), (d + 2, SsaVal::Num(rm))]);
                            temps.extend([ra, rb, rm]);
                            return Some((after_m, d.checked_add(3)?));
                        }
                    }
                    Synth::ord(out, &[ra, rb], &[], &[]);
                    env.extend([(d, SsaVal::Num(ra)), (d + 1, SsaVal::Num(rb))]);
                    temps.extend([ra, rb]);
                    return Some((after_b, d.checked_add(2)?));
                }
            }
            let (ra, t) = (self.synth.alloc()?, self.synth.tmp1()?);
            self.synth.copy_add(out, r0, ra)?;
            self.synth.copy_add(out, r1, t)?;
            Synth::ord(out, &[ra, t], &[], &[]);
            Synth::ord(out, &[t], &[], &[]);
            env.insert(d, SsaVal::Num(ra));
            temps.push(ra);
            return Some((next_cur, d.checked_add(1)?));
        }
        if let Some(m0) = self.match_is_pos(rhs, d, env) {
            let cond = self.synth.guard_reg(&m0, out, temps)?.map_or(GuardCond::False, |g| GuardCond::Pos(vec![g]));
            env.insert(d, SsaVal::Bool(cond));
            return Some((next_cur, d.checked_add(1)?));
        }
        if let Some(and_lvl) = self.helpers[Helper::And as usize] {
            if let Some((f, a0, a1)) = match_app2(self.ns, rhs) {
                if f.as_var(self.ns) == Some(and_lvl) {
                    let (m0, m1) = (self.match_is_pos(a0, d, env)?, self.match_is_pos(a1, d, env)?);
                    let (g0, g1) = (self.synth.guard_reg(&m0, out, temps)?, self.synth.guard_reg(&m1, out, temps)?);
                    let cond = match (g0, g1) {
                        (Some(a), Some(b)) if a == b => GuardCond::Pos(vec![a]),
                        (Some(a), Some(b)) => GuardCond::Pos(vec![a, b]),
                        _ => GuardCond::False,
                    };
                    env.insert(d, SsaVal::Bool(cond));
                    return Some((next_cur, d.checked_add(1)?));
                }
            }
        }
        if let Some((c_ref, t_ref, e_ref)) = match_app2(self.ns, rhs) {
            if let Some(SsaVal::Bool(cond)) = c_ref.as_var(self.ns).and_then(|l| env.get(&l)).cloned() {
                let (t_arm, e_arm) = (self.match_arm(t_ref, d, env)?, self.match_arm(e_ref, d, env)?);
                let dst = self.synth.alloc()?;
                self.synth.emit_cond(out, &cond, &t_arm, &e_arm, dst)?;
                env.insert(d, SsaVal::Num(dst));
                temps.push(dst);
                return Some((next_cur, d.checked_add(1)?));
            }
        }
        let mat = self.match_mat(rhs, d, env)?;
        let dst = self.synth.alloc()?;
        self.synth.mat_into(out, &mat, dst)?;
        env.insert(d, SsaVal::Num(dst));
        temps.push(dst);
        Some((next_cur, d.checked_add(1)?))
    }

    #[allow(clippy::too_many_arguments)]
    fn parse_seq(
        &mut self, mut cur: TermRef, mut d: u64, slots: &[u32], env: &mut HashMap<u64, SsaVal>,
        top_k: Option<u64>, call_extra: Option<(u64, Option<u64>)>, depth: usize, out: &mut Vec<BlindNode>,
    ) -> Option<()> {
        let mut temps = Vec::new();
        loop {
            if top_k.is_none() && cur.rem_k(self.ns) == Some(1) {
                return self.parse_call_finish(cur, d, slots, env, call_extra, &temps, out);
            }
            if let Some((next_cur, rhs)) = cur.peel_let(self.ns) {
                (cur, d) = self.parse_let(next_cur, rhs, d, env, &mut temps, out)?;
                continue;
            }
            if let Some(k_lvl) = top_k {
                let (head, args) = cur.unroll_apps(self.ns);
                if head.as_var(self.ns) == Some(k_lvl) && args.len() == slots.len() {
                    let mats: Vec<MatExpr> = args.into_iter().map(|a| self.match_mat(a, d, env)).collect::<Option<_>>()?;
                    return self.synth.emit_finish(slots, &mats, &temps, out);
                }
            }
            (cur, d) = self.parse_call(cur, d, env, &mut temps, depth, out)?;
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn parse_call_finish(
        &mut self, cur: TermRef, d: u64, slots: &[u32], env: &HashMap<u64, SsaVal>,
        call_extra: Option<(u64, Option<u64>)>, temps: &[u32], out: &mut Vec<BlindNode>,
    ) -> Option<()> {
        let (head, args) = cur.peel_lam(self.ns)?.unroll_apps(self.ns);
        let extra = match call_extra { None => 0, Some((_, None)) => 1, Some((_, Some(_))) => 2 };
        if head.as_var(self.ns) != Some(d) || args.len() != slots.len() + extra { return None; }
        let fd = d.checked_add(1)?;
        let mats: Vec<MatExpr> = args[..slots.len()].iter().map(|&a| self.match_mat(a, fd, env)).collect::<Option<_>>()?;
        if let Some((rem_lvl, cnt_opt)) = call_extra {
            let (pf, pa) = args[slots.len()].as_app(self.ns)?;
            if pf.as_var(self.ns) != Some(self.helpers[Helper::Pred as usize]?) || pa.as_var(self.ns) != Some(rem_lvl) {
                return None;
            }
            if let Some(cnt_lvl) = cnt_opt {
                let (sf, sa) = args[slots.len() + 1].as_app(self.ns)?;
                if sf.as_var(self.ns) != Some(self.helpers[Helper::Succ as usize]?) || sa.as_var(self.ns) != Some(cnt_lvl) {
                    return None;
                }
            }
        }
        self.synth.emit_finish(slots, &mats, temps, out)
    }

    fn parse_call(
        &mut self, cur: TermRef, d: u64, env: &mut HashMap<u64, SsaVal>,
        temps: &mut Vec<u32>, depth: usize, out: &mut Vec<BlindNode>,
    ) -> Option<(TermRef, u64)> {
        let (call_expr, cont) = cur.as_app(self.ns)?;
        if depth >= MAX_CALL_DEPTH { return None; }
        let (t_ref, step_ref, init_ref) = match_app2(self.ns, call_expr)?;
        let t_lvl = t_ref.as_var(self.ns)?;
        let t_src = self.get_num(env, t_lvl)?;
        let (init_head, init_args) = init_ref.peel_lam(self.ns)?.unroll_apps(self.ns);
        if init_head.as_var(self.ns) != Some(d) || init_args.is_empty() { return None; }
        let (arity, base) = (init_args.len(), d.checked_add(1)?);
        let (s_ref, inner_lam) = step_ref.peel_lam(self.ns)?.as_app(self.ns)?;
        if s_ref.as_var(self.ns) != Some(d) { return None; }
        let step_body = inner_lam.peel_lams(self.ns, u64::try_from(arity).ok()?)?;
        let ip_lvl = self.helpers[Helper::IsPos as usize];
        let (guard_info, cbody) = match match_app2(self.ns, step_body) {
            Some((cond_app, cb, else_s))
                if ip_lvl.is_some()
                    && else_s.as_var(self.ns) == Some(d)
                    && cond_app.as_app(self.ns).is_some_and(|(ip, _)| ip.as_var(self.ns) == ip_lvl) =>
            {
                let (_, g_ref) = cond_app.as_app(self.ns)?;
                let g_idx = usize::try_from(g_ref.as_var(self.ns)?.checked_sub(base)?).ok()?;
                let has_cnt = self.helpers[Helper::Succ as usize].is_some_and(|sl| call_body_ends_with_succ(self.ns, cb, sl));
                let k_len = arity.checked_sub(1 + usize::from(has_cnt))?;
                if k_len == 0 || g_idx >= k_len || init_args[k_len].as_var(self.ns) != Some(t_lvl) { return None; }
                (Some((g_idx, k_len, has_cnt)), cb)
            }
            _ => (None, step_body),
        };
        let k_len = guard_info.map_or(arity, |(_, k, _)| k);
        let timer_reg = self.synth.alloc()?;
        self.synth.copy_add(out, t_src, timer_reg)?;
        let mut active_regs = Vec::with_capacity(k_len);
        for &ia in &init_args[..k_len] {
            let (m, ar) = (self.match_mat(ia, base, env)?, self.synth.alloc()?);
            self.synth.mat_into(out, &m, ar)?;
            active_regs.push(ar);
        }
        let counter_reg = match guard_info {
            Some((_, _, true)) => {
                let (cm, cr) = (self.match_mat(init_args[k_len + 1], base, env)?, self.synth.alloc()?);
                self.synth.mat_into(out, &cm, cr)?;
                Some(cr)
            }
            _ => None,
        };
        let mut child_env: HashMap<u64, SsaVal> = active_regs.iter().enumerate().map(|(i, &ar)| (base + i as u64, SsaVal::Num(ar))).collect();
        let extra = guard_info.map(|(_, _, hc)| (base + k_len as u64, hc.then_some(base + k_len as u64 + 1)));
        let mut body_nodes = Vec::new();
        self.parse_seq(cbody, base.checked_add(arity as u64)?, &active_regs, &mut child_env, None, extra, depth + 1, &mut body_nodes)?;
        let g: &[u32] = guard_info.map_or(&[], |(gi, _, _)| std::slice::from_ref(&active_regs[gi]));
        let t: &[u32] = counter_reg.as_slice();
        if body_nodes.is_empty() { Synth::ord(out, &[timer_reg], g, t); }
        else { out.push(BlindNode::Call { header: Row::new([timer_reg].as_slice(), g, t), body: body_nodes }); }
        let next_cur = cont.peel_lams(self.ns, u64::try_from(arity).ok()?)?;
        for (i, &ar) in active_regs.iter().enumerate() { env.insert(d + i as u64, SsaVal::Num(ar)); temps.push(ar); }
        if guard_info.is_some() {
            env.insert(d + k_len as u64, SsaVal::Num(timer_reg)); temps.push(timer_reg);
            if let Some(cr) = counter_reg { env.insert(d + k_len as u64 + 1, SsaVal::Num(cr)); temps.push(cr); }
        }
        Some((next_cur, d.checked_add(arity as u64)?))
    }
}

pub(crate) fn recognize_compiled_pid_at(ns: &[LimbNode], root: TermRef, base_depth: u64) -> Option<CompiledPid> {
    let (mut cur, mut d, mut helpers, mut last_h) = (root, base_depth, [None; 6], None::<Helper>);
    while let Some((next, rhs)) = cur.peel_let(ns) {
        let Some(h) = match_helper(ns, rhs, d, &helpers) else { break };
        if last_h.is_some_and(|prev| h <= prev) { return None; }
        helpers[h as usize] = Some(d);
        last_h = Some(h);
        d = d.checked_add(1)?;
        cur = next;
    }
    let total_lams = cur.rem_k(ns)?;
    if total_lams < 2 { return None; }
    let width = usize::try_from(total_lams - 1).ok()?;
    let (reg_base, k_lvl) = (d, d.checked_add(width as u64)?);
    let mut rec = Recognizer { ns, helpers, synth: Synth::new(u32::try_from(width).ok()?) };
    let slots: Vec<u32> = (0..width as u32).collect();
    let mut env: HashMap<u64, SsaVal> = (0..width).map(|i| (reg_base + i as u64, SsaVal::Num(i as u32))).collect();
    let mut raw_nodes = Vec::new();
    rec.parse_seq(cur.peel_lams(ns, total_lams)?, k_lvl.checked_add(1)?, &slots, &mut env, Some(k_lvl), None, 0, &mut raw_nodes)?;
    if raw_nodes.is_empty() {
        let s = rec.synth.alloc()?;
        Synth::ord(&mut raw_nodes, &[0], &[], &[s]);
        Synth::ord(&mut raw_nodes, &[s], &[], &[0]);
    }
    let (canon_nodes, ir_to_reg) = canonicalize_blind_nodes(&raw_nodes);
    let ir = lower_tree(&canon_nodes).ok()?;
    (ir.width == ir_to_reg.len()).then_some(CompiledPid { width, nodes: canon_nodes, ir, ir_to_reg })
}

/// Recognize a closed pure-β Church CPS `limb_codec::Node` tape emitted by `pimp-codec::pid_compile`.
#[must_use]
pub fn recognize_compiled_pid(nodes: &[LimbNode]) -> Option<CompiledPid> {
    is_valid_closed(nodes).then(|| recognize_compiled_pid_at(nodes, TermRef::root(), 0))?
}
