//! Canonical pure-beta Church CPS compiler from Blind (`PID` / `PEID` / `FID` / `PFID`)
//! to Limb (`Vec<limb_codec::Node>` and `limb_codec::Rank`). Zero floats. `wasm32`-clean.

use crate::eid::{CodecError, Expr, Node as PimpNode, NodeKind};
use crate::fid::{lower_single_output, Func};
use crate::interop::{pimp_to_limb_nodes, InteropError, NatToLimb};
use crate::peid::{BridgedExpr, BridgedFunc};
use blind_bigint::Nat as BlindNat;
use blind_codec::{Limits, Node as BlindNode, Row};
use num_bigint::BigUint;
use num_traits::Zero;

#[derive(Clone, Debug)]
enum LTerm { Var(u64), Lam(Box<LTerm>), App(Box<LTerm>, Box<LTerm>) }

const HELPER_BASE: u64 = u64::MAX - 16;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(usize)]
enum Helper { Succ = 0, Add = 1, IsPos = 2, And = 3, Pred = 4, Sub = 5 }

const HELPER_ORDER: [Helper; 6] = [Helper::Succ, Helper::Add, Helper::IsPos, Helper::And, Helper::Pred, Helper::Sub];

#[inline] fn add_d(a: u64, b: u64) -> Result<u64, InteropError> { a.checked_add(b).ok_or(InteropError::DepthOverflow) }
#[inline] fn add_u(a: usize, b: usize) -> Result<usize, InteropError> { a.checked_add(b).ok_or(InteropError::DepthOverflow) }
#[inline] fn var(v: u64) -> LTerm { LTerm::Var(v) }
#[inline] fn lam(b: LTerm) -> LTerm { LTerm::Lam(Box::new(b)) }
#[inline] fn app(f: LTerm, a: LTerm) -> LTerm { LTerm::App(Box::new(f), Box::new(a)) }
#[inline] fn app2(f: LTerm, a: LTerm, b: LTerm) -> LTerm { app(app(f, a), b) }
#[inline] fn zero_term(d: u64) -> LTerm { lam(lam(var(d + 1))) }
fn lams(n: usize, mut b: LTerm) -> LTerm { for _ in 0..n { b = lam(b); } b }
fn apps(mut f: LTerm, args: impl IntoIterator<Item = LTerm>) -> LTerm { for a in args { f = app(f, a); } f }

/// Exact pure-beta Church combinators at binder depth `d` (zero eta).
fn build_helper(h: Helper, d: u64, lvls: &[Option<u64>; 6]) -> LTerm {
    match h {
        Helper::Succ => lams(3, app(var(d + 1), app2(var(d), var(d + 1), var(d + 2)))),
        Helper::Add => lams(4, app(app(var(d), var(d + 2)), app2(var(d + 1), var(d + 2), var(d + 3)))),
        Helper::IsPos => lam(app2(var(d), lams(3, var(d + 2)), lams(2, var(d + 2)))),
        Helper::And => lams(2, app2(var(d), var(d + 1), lams(2, var(d + 3)))),
        Helper::Pred => lams(3, apps(var(d), [lams(2, app(var(d + 4), app(var(d + 3), var(d + 1)))), lam(var(d + 2)), lam(var(d + 3))])),
        Helper::Sub => lams(2, app2(var(d + 1), var(lvls[Helper::Pred as usize].expect("pred")), var(d))),
    }
}

/// Iterative preorder emission of `LTerm` into `Vec<limb_codec::Node>` with exact `App.right`.
fn emit_lterm(root: &LTerm, out: &mut Vec<limb_codec::Node>) -> Result<(), InteropError> {
    enum Task<'a> { Term(&'a LTerm, u64), PatchRight(usize) }
    let mut stack = vec![Task::Term(root, 0)];
    while let Some(task) = stack.pop() {
        match task {
            Task::PatchRight(idx) => out[idx].right = out.len(),
            Task::Term(mut cur, mut d) => {
                let mut k = 0u64;
                while let LTerm::Lam(b) = cur { (k, d, cur) = (add_d(k, 1)?, add_d(d, 1)?, b); }
                match cur {
                    LTerm::Var(lvl) if *lvl >= d || *lvl == limb_codec::APP => return Err(InteropError::Codec(CodecError::VarOutOfRange { var: *lvl, depth: d })),
                    LTerm::Var(lvl) => out.push(limb_codec::Node::var(k, *lvl)),
                    LTerm::App(l, r) => { let i = out.len(); out.push(limb_codec::Node::app(k, 0)); stack.extend([Task::Term(r, d), Task::PatchRight(i), Task::Term(l, d)]); }
                    LTerm::Lam(_) => unreachable!(),
                }
            }
        }
    }
    Ok(())
}

fn resolve_and_shift(root: &mut LTerm, shift: u64, lvls: &[Option<u64>; 6]) -> Result<(), InteropError> {
    let mut stack = vec![root];
    while let Some(node) = stack.pop() {
        match node {
            LTerm::Var(v) if *v >= HELPER_BASE => *v = lvls[(*v - HELPER_BASE) as usize].ok_or(InteropError::DepthOverflow)?,
            LTerm::Var(v) => *v = add_d(*v, shift)?,
            LTerm::Lam(b) => stack.push(b),
            LTerm::App(f, a) => { stack.push(a); stack.push(f); }
        }
    }
    Ok(())
}

#[derive(Clone, Debug)]
enum RegVal { Zero, Var(u64), Sum(Vec<u64>) }
enum Frame { Let(LTerm), CallCont { call_expr: LTerm, arity: usize } }
struct Compiler { width: usize, used: [bool; 6] }

impl Compiler {
    fn use_h(&mut self, h: Helper) -> LTerm {
        self.used[h as usize] = true;
        if h == Helper::Sub { self.used[Helper::Pred as usize] = true; }
        var(HELPER_BASE + h as u64)
    }
    fn mat(rv: &RegVal, d: u64) -> LTerm {
        match rv {
            RegVal::Zero => zero_term(d),
            RegVal::Var(v) => var(*v),
            RegVal::Sum(ts) => {
                let mut acc = var(d + 1);
                for &v in ts.iter().rev() { acc = app(app(var(v), var(d)), acc); }
                lam(lam(acc))
            }
        }
    }
    fn let_v(val: LTerm, d: &mut u64, fr: &mut Vec<Frame>) -> Result<u64, InteropError> {
        let lvl = *d; *d = add_d(lvl, 1)?; fr.push(Frame::Let(val)); Ok(lvl)
    }
    fn as_var(rv: &RegVal, d: &mut u64, fr: &mut Vec<Frame>) -> Result<u64, InteropError> {
        match rv { RegVal::Var(v) => Ok(*v), _ => Self::let_v(Self::mat(rv, *d), d, fr) }
    }
    fn add_into(dst: &mut RegVal, src: RegVal) {
        match (dst, src) {
            (_, RegVal::Zero) => {}
            (d @ RegVal::Zero, s) => *d = s,
            (d @ RegVal::Var(_), RegVal::Var(b)) => if let RegVal::Var(a) = *d { *d = RegVal::Sum(vec![a, b]); },
            (d @ RegVal::Var(_), RegVal::Sum(mut bs)) => if let RegVal::Var(a) = *d { bs.insert(0, a); *d = RegVal::Sum(bs); },
            (RegVal::Sum(as_), RegVal::Var(b)) => as_.push(b),
            (RegVal::Sum(as_), RegVal::Sum(bs)) => as_.extend(bs),
        }
    }
    fn compile_seq(
        &mut self, nodes: &[BlindNode], env: &mut [RegVal], mut d: u64,
        finish: impl FnOnce(&mut Self, &[RegVal], u64) -> Result<LTerm, InteropError>,
    ) -> Result<LTerm, InteropError> {
        let mut fr = Vec::new();
        for node in nodes {
            match node {
                BlindNode::Ordinary(r) => self.compile_ord(r, env, &mut d, &mut fr)?,
                BlindNode::Call { header, body } => self.compile_call(header, body, env, &mut d, &mut fr)?,
            }
        }
        let mut body = finish(self, env, d)?;
        while let Some(frame) = fr.pop() {
            body = match frame { Frame::Let(v) => app(lam(body), v), Frame::CallCont { call_expr, arity } => app(call_expr, lams(arity, body)) };
        }
        Ok(body)
    }
    fn guarded_add(&mut self, c: u64, cur: &RegVal, dv: u64, d: &mut u64, fr: &mut Vec<Frame>) -> Result<u64, InteropError> {
        if matches!(cur, RegVal::Zero) { return Self::let_v(app2(var(c), var(dv), zero_term(*d)), d, fr); }
        let (vt, add_h) = (Self::as_var(cur, d, fr)?, self.use_h(Helper::Add));
        Self::let_v(app2(var(c), app2(add_h, var(vt), var(dv)), var(vt)), d, fr)
    }
    fn compile_ord(&mut self, row: &Row, env: &mut [RegVal], d: &mut u64, fr: &mut Vec<Frame>) -> Result<(), InteropError> {
        if row.guards.iter().chain(&row.sources).any(|&r| matches!(env[r as usize], RegVal::Zero)) { return Ok(()); }
        if row.guards.is_empty() && row.sources.len() == 1 {
            let old = std::mem::replace(&mut env[row.sources[0] as usize], RegVal::Zero);
            match row.targets.as_slice() {
                [] => {}
                [t] => Self::add_into(&mut env[*t as usize], old),
                [t0, t1] => {
                    let v = Self::as_var(&old, d, fr)?;
                    Self::add_into(&mut env[*t0 as usize], RegVal::Var(v));
                    Self::add_into(&mut env[*t1 as usize], RegVal::Var(v));
                }
                _ => unreachable!(),
            }
            return Ok(());
        }
        let c_opt = if row.guards.is_empty() { None } else {
            let ip = self.use_h(Helper::IsPos);
            let g0 = app(ip.clone(), Self::mat(&env[row.guards[0] as usize], *d));
            let ce = if row.guards.len() == 1 { g0 } else {
                let ah = self.use_h(Helper::And);
                app2(ah, g0, app(ip, Self::mat(&env[row.guards[1] as usize], *d)))
            };
            Some(Self::let_v(ce, d, fr)?)
        };
        if row.sources.len() == 1 {
            let (c, s) = (c_opt.expect("guarded"), row.sources[0] as usize);
            let vs = Self::as_var(&env[s], d, fr)?;
            let sn = Self::let_v(app2(var(c), zero_term(*d), var(vs)), d, fr)?;
            for &t in &row.targets { env[t as usize] = RegVal::Var(self.guarded_add(c, &env[t as usize], vs, d, fr)?); }
            env[s] = RegVal::Var(sn);
        } else {
            let (s0, s1) = (row.sources[0] as usize, row.sources[1] as usize);
            let (v0, v1) = (Self::as_var(&env[s0], d, fr)?, Self::as_var(&env[s1], d, fr)?);
            let sh = self.use_h(Helper::Sub);
            let a_p = Self::let_v(app2(sh.clone(), var(v0), var(v1)), d, fr)?;
            let b_p = Self::let_v(app2(sh.clone(), var(v1), var(v0)), d, fr)?;
            if !row.targets.is_empty() {
                let m = Self::let_v(app2(sh, var(v0), var(a_p)), d, fr)?;
                for &t in &row.targets {
                    let ti = t as usize;
                    if let Some(c) = c_opt { env[ti] = RegVal::Var(self.guarded_add(c, &env[ti], m, d, fr)?); }
                    else { Self::add_into(&mut env[ti], RegVal::Var(m)); }
                }
            }
            for (s, act, old) in [(s0, a_p, v0), (s1, b_p, v1)] {
                env[s] = RegVal::Var(match c_opt { Some(c) => Self::let_v(app2(var(c), var(act), var(old)), d, fr)?, None => act });
            }
        }
        Ok(())
    }
    fn compile_call(&mut self, hdr: &Row, body: &[BlindNode], env: &mut [RegVal], depth: &mut u64, fr: &mut Vec<Frame>) -> Result<(), InteropError> {
        let (t, g_opt, c_opt) = (hdr.sources[0] as usize, hdr.guards.first().map(|&x| x as usize), hdr.targets.first().map(|&x| x as usize));
        if matches!(env[t], RegVal::Zero) || g_opt.is_some_and(|g| matches!(env[g], RegVal::Zero)) { return Ok(()); }
        let mut active = Vec::new();
        collect_vars(body, &mut active);
        if let Some(g) = g_opt { active.push(g); }
        active.sort_unstable(); active.dedup();
        let (k_len, arity) = (active.len(), active.len() + if g_opt.is_some() { 1 + usize::from(c_opt.is_some()) } else { 0 });
        let (t_var, d) = (Self::as_var(&env[t], depth, fr)?, *depth);
        let base = add_d(d, 1)?;
        let mut body_env = vec![RegVal::Zero; self.width];
        for (i, &b) in active.iter().enumerate() { body_env[b] = RegVal::Var(base + i as u64); }
        let (pred_h, succ_h, ip_h) = if g_opt.is_some() {
            (Some(self.use_h(Helper::Pred)), c_opt.map(|_| self.use_h(Helper::Succ)), Some(self.use_h(Helper::IsPos)))
        } else { (None, None, None) };
        let (rem_lvl, cnt_lvl) = (base + k_len as u64, base + k_len as u64 + 1);
        let cbody = self.compile_seq(body, &mut body_env, add_d(base, arity as u64)?, |_, fin, fd| {
            let id = add_d(fd, 1)?;
            let mut args: Vec<LTerm> = active.iter().map(|&b| Self::mat(&fin[b], id)).collect();
            if let Some(ph) = &pred_h { args.push(app(ph.clone(), var(rem_lvl))); }
            if let Some(sh) = &succ_h { args.push(app(sh.clone(), var(cnt_lvl))); }
            Ok(lam(apps(var(fd), args)))
        })?;
        let step_body = match (g_opt, ip_h) {
            (Some(g), Some(ip)) => app2(app(ip, var(base + active.iter().position(|&b| b == g).expect("g") as u64)), cbody, var(d)),
            _ => cbody,
        };
        let mut init: Vec<LTerm> = active.iter().map(|&b| Self::mat(&env[b], base)).collect();
        if g_opt.is_some() { init.push(var(t_var)); if let Some(c) = c_opt { init.push(Self::mat(&env[c], base)); } }
        let step = lam(app(var(d), lams(arity, step_body)));
        fr.push(Frame::CallCont { call_expr: app2(var(t_var), step, lam(apps(var(d), init))), arity });
        *depth = add_d(d, arity as u64)?;
        for (i, &b) in active.iter().enumerate() { env[b] = RegVal::Var(d + i as u64); }
        if g_opt.is_some() {
            env[t] = RegVal::Var(d + k_len as u64);
            if let Some(c) = c_opt { env[c] = RegVal::Var(d + k_len as u64 + 1); }
        } else { env[t] = RegVal::Zero; if let Some(c) = c_opt { Self::add_into(&mut env[c], RegVal::Var(t_var)); } }
        Ok(())
    }
}

fn collect_vars(nodes: &[BlindNode], out: &mut Vec<usize>) {
    for node in nodes {
        let r = match node { BlindNode::Ordinary(r) => r, BlindNode::Call { header, .. } => header };
        out.extend(r.sources.iter().chain(&r.guards).chain(&r.targets).map(|&v| v as usize));
        if let BlindNode::Call { body, .. } = node { collect_vars(body, out); }
    }
}

fn validate_and_width(nodes: &[BlindNode]) -> Result<usize, InteropError> {
    fn walk(nodes: &[BlindNode], blk: &mut Vec<u32>, max_v: &mut Option<u32>) -> Result<(), InteropError> {
        if nodes.is_empty() { return Err(InteropError::Codec(CodecError::EmptyExpr)); }
        for node in nodes {
            let (r, is_call) = match node { BlindNode::Ordinary(r) => (r, false), BlindNode::Call { header, .. } => (header, true) };
            r.validate_disjoint().map_err(|_| InteropError::Codec(CodecError::InvalidPidTable))?;
            let ok = if is_call { r.sources.len() == 1 && r.guards.len() <= 1 && r.targets.len() <= 1 }
                     else { (1..=2).contains(&r.sources.len()) && r.guards.len() <= 2 && r.targets.len() <= 2 };
            if !ok { return Err(InteropError::Codec(CodecError::InvalidPidTable)); }
            for &v in r.sources.iter().chain(&r.guards).chain(&r.targets) {
                if blk.contains(&v) { return Err(InteropError::Codec(CodecError::VarOutOfRange { var: u64::from(v), depth: 0 })); }
                *max_v = Some(max_v.map_or(v, |m| m.max(v)));
            }
            if let BlindNode::Call { header, body } = node {
                let prev = blk.len();
                blk.push(header.sources[0]);
                if let Some(&c) = header.targets.first() { blk.push(c); }
                walk(body, blk, max_v)?; blk.truncate(prev);
            }
        }
        Ok(())
    }
    let (mut blk, mut max_v) = (Vec::new(), None);
    walk(nodes, &mut blk, &mut max_v)?;
    let w = usize::try_from(max_v.ok_or(InteropError::Codec(CodecError::EmptyExpr))?)
        .ok().and_then(|v| v.checked_add(1)).ok_or(InteropError::DepthOverflow)?;
    let _ = u64::try_from(w).map_err(|_| InteropError::DepthOverflow)?;
    Ok(w)
}

/// Compile a Blind TIPL AST into a closed pure-beta Church CPS Limb tape and its width `W`.
pub fn blind_nodes_to_limb_nodes(nodes: &[BlindNode]) -> Result<(Vec<limb_codec::Node>, usize), InteropError> {
    let width = validate_and_width(nodes)?;
    let (mut comp, k_lvl) = (Compiler { width, used: [false; 6] }, width as u64);
    let mut env: Vec<RegVal> = (0..width).map(|i| RegVal::Var(i as u64)).collect();
    let inner = comp.compile_seq(nodes, &mut env, add_d(k_lvl, 1)?, |_, fin, fd| {
        Ok(apps(var(k_lvl), fin.iter().map(|rv| Compiler::mat(rv, fd))))
    })?;
    let mut term = lams(width + 1, inner);
    let used: Vec<Helper> = HELPER_ORDER.into_iter().filter(|&h| comp.used[h as usize]).collect();
    if !used.is_empty() {
        let mut lvls = [None; 6];
        for (i, &h) in used.iter().enumerate() { lvls[h as usize] = Some(i as u64); }
        resolve_and_shift(&mut term, used.len() as u64, &lvls)?;
        for (i, &h) in used.iter().enumerate().rev() { term = app(lam(term), build_helper(h, i as u64, &lvls)); }
    }
    let mut out = Vec::new();
    emit_lterm(&term, &mut out)?;
    Ok((out, width))
}

/// Decode a Blind `PID` (`>= 1`) and compile it to a closed pure-beta Limb node tape and width.
pub fn pid_to_limb_nodes(pid: &BigUint) -> Result<(Vec<limb_codec::Node>, usize), InteropError> {
    if pid.is_zero() { return Err(InteropError::Codec(CodecError::InvalidPidTable)); }
    let nodes = blind_codec::decode(&BlindNat::from_le_bytes(&pid.to_bytes_le()), &Limits::default(), None)
        .map_err(|_| InteropError::Codec(CodecError::InvalidPidTable))?;
    blind_nodes_to_limb_nodes(&nodes)
}

/// Compile a Blind `PID` (`>= 1`) directly to its canonical closed Limb `LID` ([`limb_codec::Rank`]).
pub fn pid_to_lid(pid: &BigUint) -> Result<limb_codec::Rank, InteropError> {
    limb_codec::encode(&pid_to_limb_nodes(pid)?.0, 0).ok_or(InteropError::LimbEncodeFailed)
}

fn limb_ctx(ctx: u64, s: &NatToLimb<'_>) -> Result<u64, InteropError> {
    match s { NatToLimb::AbstractAsFree { nat_table, .. } => add_d(ctx, nat_table.len() as u64), _ => Ok(ctx) }
}

fn wrap_bridged(
    pids: &[BigUint], strat: &mut NatToLimb<'_>,
    build: impl FnOnce(u64, &mut NatToLimb<'_>) -> Result<Vec<limb_codec::Node>, InteropError>,
) -> Result<Vec<limb_codec::Node>, InteropError> {
    let p = u64::try_from(pids.len()).map_err(|_| InteropError::DepthOverflow)?;
    if pids.iter().enumerate().any(|(i, pid)| pid.is_zero() || (i > 0 && *pid <= pids[i - 1])) { return Err(InteropError::Codec(CodecError::InvalidPidTable)); }
    if p > 0 && matches!(strat, NatToLimb::AbstractAsFree { base_level, .. } if *base_level != 0) { return Err(InteropError::DepthOverflow); }
    let mut body = build(p, strat)?;
    if pids.is_empty() { return Ok(body); }
    if body.is_empty() { return Err(InteropError::Codec(CodecError::EmptyExpr)); }
    let (nat_shift, pn) = (limb_ctx(0, strat)?, pids.len());
    let (mut compiled, mut total) = (Vec::with_capacity(pn), add_u(pn, body.len())?);
    for pid in pids { let (n, _) = pid_to_limb_nodes(pid)?; total = add_u(total, n.len())?; compiled.push(n); }
    let mut out = vec![limb_codec::Node::app(0, 0); pn];
    out.reserve(total - pn);
    body[0].k = add_d(body[0].k, p)?;
    for mut n in body { if n.is_app() { n.right = add_u(n.right, pn)?; } out.push(n); }
    for (i, nodes) in compiled.into_iter().enumerate() {
        let off = out.len(); out[pn - 1 - i].right = off;
        for mut n in nodes {
            if n.is_app() { n.right = add_u(n.right, off)?; } else if nat_shift > 0 { n.v = add_d(n.v, nat_shift)?; }
            out.push(n);
        }
    }
    Ok(out)
}

/// Compile a bridged Pimp expression (`PEID`) into `((λP_0..P_{p-1}. <expr>) L_0) ... L_{p-1}`.
pub fn peid_to_limb_nodes(be: &BridgedExpr, nat_strategy: &mut NatToLimb<'_>) -> Result<Vec<limb_codec::Node>, InteropError> {
    wrap_bridged(&be.pids, nat_strategy, |p, s| pimp_to_limb_nodes(&be.expr, p, s))
}

/// Compile a bridged Pimp expression (`PEID`) directly into a Limb `LID` ([`limb_codec::Rank`]).
pub fn peid_to_lid(be: &BridgedExpr, nat_strategy: &mut NatToLimb<'_>) -> Result<limb_codec::Rank, InteropError> {
    let nodes = peid_to_limb_nodes(be, nat_strategy)?;
    limb_codec::encode(&nodes, limb_ctx(0, nat_strategy)?).ok_or(InteropError::LimbEncodeFailed)
}

/// Compile a Pimp [`Func`] (`FID`) at `context` into a Limb node tape (1-output via `lower_single_output`,
/// multi-output via CPS `λx_0..x_{k-1}. (assigns...) (λcont. cont R_0 ... R_{m-1})`).
pub fn fid_to_limb_nodes(func: &Func, context: u64, nat_strategy: &mut NatToLimb<'_>) -> Result<Vec<limb_codec::Node>, InteropError> {
    if func.returns.is_empty() { return Err(InteropError::Codec(CodecError::EmptyReturns)); }
    if func.returns.len() == 1 {
        return pimp_to_limb_nodes(&lower_single_output(func).ok_or(InteropError::Codec(CodecError::EmptyExpr))?, context, nat_strategy);
    }
    let (ret_d, m) = (add_d(add_d(context, func.arity)?, func.assigns.len() as u64)?, func.returns.len());
    let mut cps = Vec::with_capacity(m + 1 + func.returns.iter().map(|r| r.nodes.len()).sum::<usize>());
    for i in 0..m { cps.push(PimpNode { k: u64::from(i == 0), kind: NodeKind::App { right: 0 } }); }
    cps.push(PimpNode { k: 0, kind: NodeKind::Var(ret_d) });
    for (j, ret) in func.returns.iter().enumerate() {
        if ret.nodes.is_empty() { return Err(InteropError::Codec(CodecError::EmptyExpr)); }
        let off = cps.len(); cps[m - 1 - j].kind = NodeKind::App { right: off };
        for n in &ret.nodes {
            let kind = match &n.kind {
                NodeKind::App { right } => NodeKind::App { right: add_u(*right, off)? },
                NodeKind::Var(v) if *v >= ret_d => NodeKind::Var(add_d(*v, 1)?),
                other => other.clone(),
            };
            cps.push(PimpNode { k: n.k, kind });
        }
    }
    let wrapped = Func { arity: func.arity, assigns: func.assigns.clone(), returns: vec![Expr { nodes: cps }] };
    pimp_to_limb_nodes(&lower_single_output(&wrapped).ok_or(InteropError::Codec(CodecError::EmptyExpr))?, context, nat_strategy)
}

/// Compile a bridged Pimp function (`PFID`) into `((λP_0..P_{p-1}. <func>) L_0) ... L_{p-1}`.
pub fn pfid_to_limb_nodes(bf: &BridgedFunc, nat_strategy: &mut NatToLimb<'_>) -> Result<Vec<limb_codec::Node>, InteropError> {
    wrap_bridged(&bf.pids, nat_strategy, |p, s| fid_to_limb_nodes(&bf.func, p, s))
}

/// Compile a bridged Pimp function (`PFID`) directly into a Limb `LID` ([`limb_codec::Rank`]).
pub fn pfid_to_lid(bf: &BridgedFunc, nat_strategy: &mut NatToLimb<'_>) -> Result<limb_codec::Rank, InteropError> {
    let nodes = pfid_to_limb_nodes(bf, nat_strategy)?;
    limb_codec::encode(&nodes, limb_ctx(0, nat_strategy)?).ok_or(InteropError::LimbEncodeFailed)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::peid::{decode_peid_u64, decode_pfid_u64};
    use limb_codec::prelude::is_valid_closed;

    #[derive(Clone)]
    enum Val { Clo(usize, u64, Vec<Val>), Inc, Num(u64), Tuple(Vec<u64>), Collect(usize, Vec<u64>) }

    fn eval_at(ns: &[limb_codec::Node], i: usize, skip: u64, env: Vec<Val>) -> Val {
        let n = ns[i];
        if n.k > skip { return Val::Clo(i, n.k - skip, env); }
        if !n.is_app() { return env[n.v as usize].clone(); }
        apply(ns, eval_at(ns, i + 1, 0, env.clone()), eval_at(ns, n.right, 0, env))
    }
    fn apply(ns: &[limb_codec::Node], f: Val, a: Val) -> Val {
        match f {
            Val::Clo(i, rem, mut env) => { env.push(a); eval_at(ns, i, ns[i].k - (rem - 1), env) }
            Val::Inc => match a { Val::Num(x) => Val::Num(x + 1), _ => panic!() },
            Val::Collect(rem, mut acc) => {
                let Val::Num(v) = apply(ns, apply(ns, a, Val::Inc), Val::Num(0)) else { panic!() };
                acc.push(v);
                if rem <= 1 { Val::Tuple(acc) } else { Val::Collect(rem - 1, acc) }
            }
            _ => panic!(),
        }
    }
    fn run_cps(nodes: &[limb_codec::Node], inputs: &[u64]) -> Vec<u64> {
        let (mut tape, mut starts) = (nodes.to_vec(), Vec::with_capacity(inputs.len()));
        for &n in inputs {
            starts.push(tape.len());
            let e = Expr { nodes: vec![PimpNode { k: 0, kind: NodeKind::Nat(BigUint::from(n)) }] };
            let mut cn = pimp_to_limb_nodes(&e, 0, &mut NatToLimb::Unfold { max_nat: 100 }).unwrap();
            let off = tape.len();
            for node in &mut cn { if node.is_app() { node.right += off; } }
            tape.extend(cn);
        }
        let mut cur = eval_at(&tape, 0, 0, Vec::new());
        for s in starts { cur = apply(&tape, cur, eval_at(&tape, s, 0, Vec::new())); }
        let Val::Tuple(out) = apply(&tape, cur, Val::Collect(inputs.len(), Vec::new())) else { panic!() };
        out
    }
    fn ord(s: &[u32], g: &[u32], t: &[u32]) -> BlindNode { BlindNode::Ordinary(Row::new(s, g, t)) }
    fn ev(k: u64, v: u64) -> Expr { Expr { nodes: vec![PimpNode { k, kind: NodeKind::Var(v) }] } }

    #[test]
    fn dollar_add_and_pids_1_to_50_roundtrip() {
        let (limb, w) = blind_nodes_to_limb_nodes(&[ord(&[0], &[], &[2]), ord(&[1], &[], &[2])]).unwrap();
        assert_eq!((w, limb.len()), (3, 19));
        assert!(is_valid_closed(&limb));
        let mut back = Vec::new();
        limb_codec::encode(&limb, 0).unwrap().decode(0, &mut back).unwrap();
        assert_eq!((&back, run_cps(&limb, &[3, 5, 2])), (&limb, vec![0, 0, 10]));
        for pid in (1u64..=50).chain([415, 11_151]) {
            let bp = BigUint::from(pid);
            let (nodes, w) = pid_to_limb_nodes(&bp).unwrap();
            assert!(w >= 1 && is_valid_closed(&nodes), "PID {pid}");
            back.clear();
            pid_to_lid(&bp).unwrap().decode(0, &mut back).unwrap();
            assert_eq!(back, nodes, "PID {pid}");
        }
        let (p19, _) = pid_to_limb_nodes(&BigUint::from(19u32)).unwrap();
        assert_eq!((run_cps(&p19, &[0, 4]), run_cps(&p19, &[3, 4])), (vec![0, 4], vec![0, 0]));
    }

    #[test]
    fn delta_guard_guarded_call_and_bridged_lids() {
        let (dl, _) = blind_nodes_to_limb_nodes(&[ord(&[0, 1], &[], &[2])]).unwrap();
        let (gl, _) = blind_nodes_to_limb_nodes(&[ord(&[0], &[1, 2], &[3])]).unwrap();
        let (cl, _) = blind_nodes_to_limb_nodes(&[BlindNode::Call {
            header: Row::new([0].as_slice(), [1].as_slice(), [2].as_slice()),
            body: vec![ord(&[1, 3], &[], &[4]), ord(&[4], &[], &[3])],
        }]).unwrap();
        assert!(is_valid_closed(&dl) && is_valid_closed(&gl) && is_valid_closed(&cl));
        assert_eq!((run_cps(&dl, &[5, 2, 1]), run_cps(&dl, &[2, 5, 1])), (vec![3, 0, 3], vec![0, 3, 3]));
        assert_eq!((run_cps(&gl, &[4, 1, 0, 2]), run_cps(&gl, &[4, 2, 3, 2])), (vec![4, 1, 0, 2], vec![0, 2, 3, 6]));
        assert_eq!((run_cps(&cl, &[5, 2, 10, 1, 0]), run_cps(&cl, &[2, 5, 10, 1, 0])), (vec![3, 0, 12, 1, 0], vec![0, 3, 12, 1, 0]));
        let mut dec = Vec::new();
        for n in 0u64..40 {
            for r in [peid_to_lid(&decode_peid_u64(n).unwrap(), &mut NatToLimb::BalancedBinary).unwrap(),
                      pfid_to_lid(&decode_pfid_u64(n).unwrap(), &mut NatToLimb::BalancedBinary).unwrap()] {
                dec.clear();
                r.decode(0, &mut dec).unwrap();
                assert!(is_valid_closed(&dec), "n={n}");
            }
        }
        let bf = BridgedFunc {
            pids: vec![BigUint::from(1u32), BigUint::from(19u32)],
            func: Func { arity: 1, assigns: vec![ev(0, 2)], returns: vec![ev(1, 4), ev(0, 3)] },
        };
        dec.clear();
        pfid_to_lid(&bf, &mut NatToLimb::Reject).unwrap().decode(0, &mut dec).unwrap();
        assert!(is_valid_closed(&dec));
    }
}
