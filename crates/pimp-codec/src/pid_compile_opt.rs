//! Pure-beta (ZERO eta) optimizing compiler (`pid_compile --opt`) from Blind TIPL AST
//! to compressed Limb node tapes.
//!
//! Optimizations (all strictly pure-beta preserving):
//! (a) Direct Church-Nat branching `g (λ_. T) E` (eliminates `IsPos`), 2-guard nested branching
//!     (eliminates `And`), and 1-active-var unguarded `Call` unboxing (`PID 19`: 17 -> 9 nodes).
//! (b) Always inline `Sub` as `b pred a` (saves 6 nodes), and inline 1-use `Pred`/`Succ`/`Add`.
//! (c) Single-use `let` inlining + dead-`let` elimination (never inlining into a `Call` body).
//! (d) `(b - a) + min(a, b) = b` symbolic cancellation in `add_into`.
//! (e) Entry-exit-zero `Call` scratch elision ONLY when `env[b] == Zero` at entry (`b != guard`)
//!     AND `fin[b] == Zero` at body exit (sound monotone fixpoint).

use crate::eid::CodecError;
use crate::interop::InteropError;
use crate::pid_compile::{add_d, collect_vars, validate_and_width, Helper};
use blind_codec::{Node as BlindNode, Row};

#[derive(Clone, Debug)]
enum OTerm { Ref(u32), Helper(Helper), Lam(u32, Box<OTerm>), App(Box<OTerm>, Box<OTerm>), Loop(Box<OTerm>) }
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Tag { Plain, Diff(u32, u32), Min(u32, u32) }
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Atom { id: u32, tag: Tag }
impl Atom { #[inline] fn plain(id: u32) -> Self { Self { id, tag: Tag::Plain } } }
#[derive(Clone, Debug)]
enum RegVal { Zero, Atom(Atom), Sum(Vec<Atom>) }
#[derive(Clone, Copy)]
enum Cond { One(u32), TwoDirect(u32, u32), Bool(u32) }
enum OFrame { Let { id: u32, rhs: OTerm }, CallCont { call_expr: OTerm, params: Vec<u32> } }

#[inline] fn oref(id: u32) -> OTerm { OTerm::Ref(id) }
#[inline] fn olam(id: u32, b: OTerm) -> OTerm { OTerm::Lam(id, Box::new(b)) }
#[inline] fn oapp(f: OTerm, a: OTerm) -> OTerm { OTerm::App(Box::new(f), Box::new(a)) }
#[inline] fn oapp2(f: OTerm, a: OTerm, b: OTerm) -> OTerm { oapp(oapp(f, a), b) }
fn olams(ids: &[u32], mut b: OTerm) -> OTerm { for &id in ids.iter().rev() { b = olam(id, b); } b }
fn oapps(mut f: OTerm, args: impl IntoIterator<Item = OTerm>) -> OTerm { for a in args { f = oapp(f, a); } f }

fn cancel_pair(x: Atom, y: Atom) -> Option<Atom> {
    match (x.tag, y.tag) {
        (Tag::Diff(a, b), Tag::Min(p, q)) | (Tag::Min(p, q), Tag::Diff(a, b))
            if (a == p && b == q) || (a == q && b == p) => Some(Atom::plain(a)),
        _ => None,
    }
}

fn push_atom(atoms: &mut Vec<Atom>, incoming: Atom) {
    for i in 0..atoms.len() {
        if let Some(s) = cancel_pair(atoms[i], incoming) { atoms.remove(i); push_atom(atoms, s); return; }
    }
    atoms.push(incoming);
}

fn count_ref(root: &OTerm, target: u32) -> (usize, bool) {
    let (mut stack, mut uses, mut in_loop) = (vec![(root, false)], 0usize, false);
    while let Some((node, lp)) = stack.pop() {
        match node {
            OTerm::Ref(id) if *id == target => { uses += 1; in_loop |= lp; }
            OTerm::Ref(_) | OTerm::Helper(_) => {}
            OTerm::Lam(_, b) => stack.push((b, lp)),
            OTerm::Loop(b) => stack.push((b, true)),
            OTerm::App(f, a) => { stack.push((a, lp)); stack.push((f, lp)); }
        }
    }
    (uses, in_loop)
}

fn subst_once(root: &mut OTerm, target: u32, repl: OTerm) {
    let mut stack = vec![root];
    while let Some(node) = stack.pop() {
        match node {
            OTerm::Ref(id) if *id == target => { *node = repl; return; }
            OTerm::Ref(_) | OTerm::Helper(_) => {}
            OTerm::Lam(_, b) | OTerm::Loop(b) => stack.push(b),
            OTerm::App(f, a) => { stack.push(a); stack.push(f); }
        }
    }
}

fn count_helpers(root: &OTerm) -> [usize; 6] {
    let (mut counts, mut stack) = ([0usize; 6], vec![root]);
    while let Some(node) = stack.pop() {
        match node {
            OTerm::Helper(h) => counts[*h as usize] += 1,
            OTerm::Ref(_) => {}
            OTerm::Lam(_, b) | OTerm::Loop(b) => stack.push(b),
            OTerm::App(f, a) => { stack.push(a); stack.push(f); }
        }
    }
    counts
}

struct OptCompiler { width: usize, next_id: u32 }

impl OptCompiler {
    fn fresh(&mut self) -> Result<u32, InteropError> {
        let id = self.next_id;
        self.next_id = id.checked_add(1).ok_or(InteropError::DepthOverflow)?;
        Ok(id)
    }
    fn fresh_n(&mut self, n: usize) -> Result<Vec<u32>, InteropError> { (0..n).map(|_| self.fresh()).collect() }
    fn zero(&mut self) -> Result<OTerm, InteropError> { let (f, x) = (self.fresh()?, self.fresh()?); Ok(olam(f, olam(x, oref(x)))) }
    fn church_bool(&mut self, v: bool) -> Result<OTerm, InteropError> { let (t, e) = (self.fresh()?, self.fresh()?); Ok(olam(t, olam(e, oref(if v { t } else { e })))) }
    fn succ_app(&mut self, n: OTerm) -> Result<OTerm, InteropError> {
        let (f, x) = (self.fresh()?, self.fresh()?);
        Ok(olam(f, olam(x, oapp(oref(f), oapp2(n, oref(f), oref(x))))))
    }
    fn add_app(&mut self, a: OTerm, b: OTerm) -> Result<OTerm, InteropError> {
        let (f, x) = (self.fresh()?, self.fresh()?);
        Ok(olam(f, olam(x, oapp(oapp(a, oref(f)), oapp2(b, oref(f), oref(x))))))
    }
    fn pred_app(&mut self, n: OTerm) -> Result<OTerm, InteropError> {
        let (f, x, g, h, u1, u2) = (self.fresh()?, self.fresh()?, self.fresh()?, self.fresh()?, self.fresh()?, self.fresh()?);
        Ok(olam(f, olam(x, oapps(n, [olam(g, olam(h, oapp(oref(h), oapp(oref(g), oref(f))))), olam(u1, oref(x)), olam(u2, oref(u2))]))))
    }
    fn build_helper(&mut self, h: Helper) -> Result<OTerm, InteropError> {
        match h {
            Helper::Succ => { let n = self.fresh()?; Ok(olam(n, self.succ_app(oref(n))?)) }
            Helper::Add => { let (a, b) = (self.fresh()?, self.fresh()?); Ok(olam(a, olam(b, self.add_app(oref(a), oref(b))?))) }
            Helper::Pred => { let n = self.fresh()?; Ok(olam(n, self.pred_app(oref(n))?)) }
            Helper::IsPos | Helper::And | Helper::Sub => unreachable!(),
        }
    }
    fn mat(&mut self, rv: &RegVal) -> Result<OTerm, InteropError> {
        match rv {
            RegVal::Zero => self.zero(),
            RegVal::Atom(a) => Ok(oref(a.id)),
            RegVal::Sum(ts) => {
                let (f, x) = (self.fresh()?, self.fresh()?);
                let mut acc = oref(x);
                for a in ts.iter().rev() { acc = oapp(oapp(oref(a.id), oref(f)), acc); }
                Ok(olam(f, olam(x, acc)))
            }
        }
    }
    fn let_v(&mut self, rhs: OTerm, fr: &mut Vec<OFrame>) -> Result<u32, InteropError> {
        let id = self.fresh()?; fr.push(OFrame::Let { id, rhs }); Ok(id)
    }
    fn as_var(&mut self, rv: &RegVal, fr: &mut Vec<OFrame>) -> Result<u32, InteropError> {
        match rv { RegVal::Atom(a) => Ok(a.id), _ => { let t = self.mat(rv)?; self.let_v(t, fr) } }
    }
    fn add_into(dst: &mut RegVal, src: RegVal) {
        let mut atoms = match std::mem::replace(dst, RegVal::Zero) { RegVal::Zero => Vec::new(), RegVal::Atom(a) => vec![a], RegVal::Sum(v) => v };
        match src { RegVal::Zero => {} RegVal::Atom(a) => push_atom(&mut atoms, a), RegVal::Sum(v) => for a in v { push_atom(&mut atoms, a); } }
        *dst = match atoms.len() { 0 => RegVal::Zero, 1 => RegVal::Atom(atoms[0]), _ => RegVal::Sum(atoms) };
    }
    fn mk_cond(&mut self, guards: &[u32], branches: usize, env: &[RegVal], fr: &mut Vec<OFrame>) -> Result<Option<Cond>, InteropError> {
        match guards {
            [] => Ok(None),
            [g0] => Ok(Some(Cond::One(self.as_var(&env[*g0 as usize], fr)?))),
            [g0, g1] => {
                let (v0, v1) = (self.as_var(&env[*g0 as usize], fr)?, self.as_var(&env[*g1 as usize], fr)?);
                if branches <= 2 { return Ok(Some(Cond::TwoDirect(v0, v1))); }
                let (u0, u1) = (self.fresh()?, self.fresh()?);
                let (ct, cf1, cf2) = (self.church_bool(true)?, self.church_bool(false)?, self.church_bool(false)?);
                let expr = oapp2(oref(v0), olam(u0, oapp2(oref(v1), olam(u1, ct), cf1)), cf2);
                Ok(Some(Cond::Bool(self.let_v(expr, fr)?)))
            }
            _ => unreachable!(),
        }
    }
    fn branch(&mut self, cond: Cond, then_t: OTerm, mut mk_else: impl FnMut(&mut Self) -> Result<OTerm, InteropError>) -> Result<OTerm, InteropError> {
        match cond {
            Cond::One(g) => { let (u, e) = (self.fresh()?, mk_else(self)?); Ok(oapp2(oref(g), olam(u, then_t), e)) }
            Cond::TwoDirect(g0, g1) => {
                let (u0, u1, e1, e2) = (self.fresh()?, self.fresh()?, mk_else(self)?, mk_else(self)?);
                Ok(oapp2(oref(g0), olam(u0, oapp2(oref(g1), olam(u1, then_t), e1)), e2))
            }
            Cond::Bool(c) => Ok(oapp2(oref(c), then_t, mk_else(self)?)),
        }
    }
    fn guarded_add(&mut self, cond: Cond, cur: &RegVal, dv: u32, fr: &mut Vec<OFrame>) -> Result<u32, InteropError> {
        if matches!(cur, RegVal::Zero) { let e = self.branch(cond, oref(dv), Self::zero)?; return self.let_v(e, fr); }
        let vt = self.as_var(cur, fr)?;
        let e = self.branch(cond, oapp2(OTerm::Helper(Helper::Add), oref(vt), oref(dv)), |_| Ok(oref(vt)))?;
        self.let_v(e, fr)
    }
    fn compile_seq(&mut self, nodes: &[BlindNode], env: &mut [RegVal], finish: impl FnOnce(&mut Self, &[RegVal]) -> Result<OTerm, InteropError>) -> Result<OTerm, InteropError> {
        let mut fr = Vec::new();
        for node in nodes {
            match node {
                BlindNode::Ordinary(r) => self.compile_ord(r, env, &mut fr)?,
                BlindNode::Call { header, body } => self.compile_call(header, body, env, &mut fr)?,
            }
        }
        let mut body = finish(self, env)?;
        while let Some(frame) = fr.pop() {
            match frame {
                OFrame::Let { id, rhs } => match count_ref(&body, id) {
                    (0, _) => {}
                    (1, false) => subst_once(&mut body, id, rhs),
                    _ => body = oapp(olam(id, body), rhs),
                },
                OFrame::CallCont { call_expr, params } => body = oapp(call_expr, olams(&params, body)),
            }
        }
        Ok(body)
    }
    fn compile_ord(&mut self, row: &Row, env: &mut [RegVal], fr: &mut Vec<OFrame>) -> Result<(), InteropError> {
        if row.guards.iter().chain(&row.sources).any(|&r| matches!(env[r as usize], RegVal::Zero)) { return Ok(()); }
        if row.guards.is_empty() && row.sources.len() == 1 {
            let old = std::mem::replace(&mut env[row.sources[0] as usize], RegVal::Zero);
            match row.targets.as_slice() {
                [] => {}
                [t] => Self::add_into(&mut env[*t as usize], old),
                [t0, t1] => {
                    let atom = match old { RegVal::Atom(a) => a, o => Atom::plain(self.as_var(&o, fr)?) };
                    Self::add_into(&mut env[*t0 as usize], RegVal::Atom(atom));
                    Self::add_into(&mut env[*t1 as usize], RegVal::Atom(atom));
                }
                _ => unreachable!(),
            }
            return Ok(());
        }
        let cond_opt = self.mk_cond(&row.guards, row.sources.len() + row.targets.len(), env, fr)?;
        if row.sources.len() == 1 {
            let (cond, s) = (cond_opt.expect("guarded"), row.sources[0] as usize);
            let (vs, z) = (self.as_var(&env[s], fr)?, self.zero()?);
            let br = self.branch(cond, z, |_| Ok(oref(vs)))?;
            let sn = self.let_v(br, fr)?;
            for &t in &row.targets { env[t as usize] = RegVal::Atom(Atom::plain(self.guarded_add(cond, &env[t as usize], vs, fr)?)); }
            env[s] = RegVal::Atom(Atom::plain(sn));
        } else {
            let (s0, s1) = (row.sources[0] as usize, row.sources[1] as usize);
            let (v0, v1) = (self.as_var(&env[s0], fr)?, self.as_var(&env[s1], fr)?);
            if v0 == v1 {
                if let Some(cond) = cond_opt {
                    let z = self.zero()?;
                    let br = self.branch(cond, z, |_| Ok(oref(v0)))?;
                    let sn = self.let_v(br, fr)?;
                    for &t in &row.targets { env[t as usize] = RegVal::Atom(Atom::plain(self.guarded_add(cond, &env[t as usize], v0, fr)?)); }
                    (env[s0], env[s1]) = (RegVal::Atom(Atom::plain(sn)), RegVal::Atom(Atom::plain(sn)));
                } else {
                    (env[s0], env[s1]) = (RegVal::Zero, RegVal::Zero);
                    for &t in &row.targets { Self::add_into(&mut env[t as usize], RegVal::Atom(Atom::plain(v0))); }
                }
                return Ok(());
            }
            let a_p = self.let_v(oapp2(oref(v1), OTerm::Helper(Helper::Pred), oref(v0)), fr)?;
            let b_p = self.let_v(oapp2(oref(v0), OTerm::Helper(Helper::Pred), oref(v1)), fr)?;
            if !row.targets.is_empty() {
                let m = self.let_v(oapp2(oref(a_p), OTerm::Helper(Helper::Pred), oref(v0)), fr)?;
                for &t in &row.targets {
                    let ti = t as usize;
                    if let Some(cond) = cond_opt { env[ti] = RegVal::Atom(Atom::plain(self.guarded_add(cond, &env[ti], m, fr)?)); }
                    else { Self::add_into(&mut env[ti], RegVal::Atom(Atom { id: m, tag: Tag::Min(v0, v1) })); }
                }
            }
            if let Some(cond) = cond_opt {
                for (s, act, old) in [(s0, a_p, v0), (s1, b_p, v1)] {
                    let br = self.branch(cond, oref(act), |_| Ok(oref(old)))?;
                    env[s] = RegVal::Atom(Atom::plain(self.let_v(br, fr)?));
                }
            } else {
                env[s0] = RegVal::Atom(Atom { id: a_p, tag: Tag::Diff(v0, v1) });
                env[s1] = RegVal::Atom(Atom { id: b_p, tag: Tag::Diff(v1, v0) });
            }
        }
        Ok(())
    }
    fn resolve_active(&mut self, body: &[BlindNode], env: &[RegVal], g_opt: Option<usize>) -> Result<Vec<usize>, InteropError> {
        let mut raw = Vec::new();
        collect_vars(body, &mut raw);
        if let Some(g) = g_opt { raw.push(g); }
        raw.sort_unstable(); raw.dedup();
        let mut elided: Vec<usize> = raw.iter().copied().filter(|&b| g_opt != Some(b) && matches!(env[b], RegVal::Zero)).collect();
        if elided.is_empty() { return Ok(raw); }
        loop {
            let saved = self.next_id;
            let active: Vec<usize> = raw.iter().copied().filter(|b| !elided.contains(b)).collect();
            let mut body_env = vec![RegVal::Zero; self.width];
            for &b in &active { body_env[b] = RegVal::Atom(Atom::plain(self.fresh()?)); }
            let _ = self.compile_seq(body, &mut body_env, |this, _| this.zero())?;
            self.next_id = saved;
            let prev = elided.len();
            elided.retain(|&b| matches!(body_env[b], RegVal::Zero));
            if elided.len() == prev { return Ok(active); }
        }
    }
    fn compile_call(&mut self, hdr: &Row, body: &[BlindNode], env: &mut [RegVal], fr: &mut Vec<OFrame>) -> Result<(), InteropError> {
        let (t, g_opt, c_opt) = (hdr.sources[0] as usize, hdr.guards.first().map(|&x| x as usize), hdr.targets.first().map(|&x| x as usize));
        if matches!(env[t], RegVal::Zero) || g_opt.is_some_and(|g| matches!(env[g], RegVal::Zero)) { return Ok(()); }
        let active = self.resolve_active(body, env, g_opt)?;
        if g_opt.is_none() && active.is_empty() {
            let old_t = std::mem::replace(&mut env[t], RegVal::Zero);
            if let Some(c) = c_opt { Self::add_into(&mut env[c], old_t); }
            return Ok(());
        }
        if g_opt.is_none() && active.len() == 1 {
            let a = active[0];
            let (t_term, tv_opt) = if c_opt.is_some() { let tv = self.as_var(&env[t], fr)?; (oref(tv), Some(tv)) }
                                   else { (self.mat(&env[t])?, None) };
            let a_param = self.fresh()?;
            let mut body_env = vec![RegVal::Zero; self.width];
            body_env[a] = RegVal::Atom(Atom::plain(a_param));
            let step_body = self.compile_seq(body, &mut body_env, |this, fin| this.mat(&fin[a]))?;
            let (step, init) = (OTerm::Loop(Box::new(olam(a_param, step_body))), self.mat(&env[a])?);
            env[a] = RegVal::Atom(Atom::plain(self.let_v(oapp2(t_term, step, init), fr)?));
            env[t] = RegVal::Zero;
            if let (Some(c), Some(tv)) = (c_opt, tv_opt) { Self::add_into(&mut env[c], RegVal::Atom(Atom::plain(tv))); }
            return Ok(());
        }
        let k_len = active.len();
        let arity = k_len + if g_opt.is_some() { 1 + usize::from(c_opt.is_some()) } else { 0 };
        let (t_var, s_param, body_params) = (self.as_var(&env[t], fr)?, self.fresh()?, self.fresh_n(arity)?);
        let mut body_env = vec![RegVal::Zero; self.width];
        for (i, &b) in active.iter().enumerate() { body_env[b] = RegVal::Atom(Atom::plain(body_params[i])); }
        let cbody = self.compile_seq(body, &mut body_env, |this, fin| {
            let k_next = this.fresh()?;
            let mut args: Vec<OTerm> = active.iter().map(|&b| this.mat(&fin[b])).collect::<Result<_, _>>()?;
            if g_opt.is_some() {
                args.push(oapp(OTerm::Helper(Helper::Pred), oref(body_params[k_len])));
                if c_opt.is_some() { args.push(oapp(OTerm::Helper(Helper::Succ), oref(body_params[k_len + 1]))); }
            }
            Ok(olam(k_next, oapps(oref(k_next), args)))
        })?;
        let step_body = if let Some(g) = g_opt {
            let (u, g_idx) = (self.fresh()?, active.iter().position(|&b| b == g).expect("g"));
            oapp2(oref(body_params[g_idx]), olam(u, cbody), oref(s_param))
        } else { cbody };
        let step = OTerm::Loop(Box::new(olam(s_param, oapp(oref(s_param), olams(&body_params, step_body)))));
        let k_init = self.fresh()?;
        let mut init_args: Vec<OTerm> = active.iter().map(|&b| self.mat(&env[b])).collect::<Result<_, _>>()?;
        if g_opt.is_some() {
            init_args.push(oref(t_var));
            if let Some(c) = c_opt { init_args.push(self.mat(&env[c])?); }
        }
        let (init, cont_params) = (olam(k_init, oapps(oref(k_init), init_args)), self.fresh_n(arity)?);
        fr.push(OFrame::CallCont { call_expr: oapp2(oref(t_var), step, init), params: cont_params.clone() });
        for (i, &b) in active.iter().enumerate() { env[b] = RegVal::Atom(Atom::plain(cont_params[i])); }
        if g_opt.is_some() {
            env[t] = RegVal::Atom(Atom::plain(cont_params[k_len]));
            if let Some(c) = c_opt { env[c] = RegVal::Atom(Atom::plain(cont_params[k_len + 1])); }
        } else {
            env[t] = RegVal::Zero;
            if let Some(c) = c_opt { Self::add_into(&mut env[c], RegVal::Atom(Atom::plain(t_var))); }
        }
        Ok(())
    }
    fn rewrite_helpers(&mut self, root: &mut OTerm, inline: &[bool; 6], bound: &[Option<u32>; 6]) -> Result<(), InteropError> {
        let mut stack = vec![root];
        while let Some(node) = stack.pop() {
            if inline[Helper::Add as usize] {
                if let OTerm::App(f, b) = node {
                    if let OTerm::App(hh, a) = f.as_mut() {
                        if matches!(hh.as_ref(), OTerm::Helper(Helper::Add)) {
                            let (a_t, b_t) = (std::mem::replace(a.as_mut(), oref(0)), std::mem::replace(b.as_mut(), oref(0)));
                            *node = self.add_app(a_t, b_t)?;
                            stack.push(node); continue;
                        }
                    }
                }
            }
            if let OTerm::App(hh, n) = node {
                match hh.as_ref() {
                    OTerm::Helper(Helper::Succ) if inline[Helper::Succ as usize] => {
                        let n_t = std::mem::replace(n.as_mut(), oref(0));
                        *node = self.succ_app(n_t)?; stack.push(node); continue;
                    }
                    OTerm::Helper(Helper::Pred) if inline[Helper::Pred as usize] => {
                        let n_t = std::mem::replace(n.as_mut(), oref(0));
                        *node = self.pred_app(n_t)?; stack.push(node); continue;
                    }
                    _ => {}
                }
            }
            match node {
                OTerm::Helper(h) => {
                    let hi = *h as usize;
                    *node = if inline[hi] { self.build_helper(*h)? } else { oref(bound[hi].ok_or(InteropError::DepthOverflow)?) };
                }
                OTerm::Ref(_) => {}
                OTerm::Lam(_, b) | OTerm::Loop(b) => stack.push(b),
                OTerm::App(f, a) => { stack.push(a); stack.push(f); }
            }
        }
        Ok(())
    }
}

fn emit_oterm(root: &OTerm, num_ids: usize, out: &mut Vec<limb_codec::Node>) -> Result<(), InteropError> {
    enum Task<'a> { Term(&'a OTerm, u64), PatchRight(usize), Restore(usize, u64) }
    let (mut lvls, mut stack) = (vec![u64::MAX; num_ids], vec![Task::Term(root, 0)]);
    while let Some(task) = stack.pop() {
        match task {
            Task::PatchRight(idx) => out[idx].right = out.len(),
            Task::Restore(id, prev) => lvls[id] = prev,
            Task::Term(mut cur, mut d) => {
                let mut k = 0u64;
                loop {
                    match cur {
                        OTerm::Lam(id, b) => {
                            let idx = *id as usize;
                            stack.push(Task::Restore(idx, lvls[idx]));
                            lvls[idx] = d;
                            (k, d, cur) = (add_d(k, 1)?, add_d(d, 1)?, b);
                        }
                        OTerm::Loop(b) => cur = b,
                        _ => break,
                    }
                }
                match cur {
                    OTerm::Ref(id) => {
                        let lvl = lvls[*id as usize];
                        if lvl >= d || lvl == limb_codec::APP { return Err(InteropError::Codec(CodecError::VarOutOfRange { var: lvl, depth: d })); }
                        out.push(limb_codec::Node::var(k, lvl));
                    }
                    OTerm::App(l, r) => {
                        let i = out.len();
                        out.push(limb_codec::Node::app(k, 0));
                        stack.extend([Task::Term(r, d), Task::PatchRight(i), Task::Term(l, d)]);
                    }
                    OTerm::Helper(_) | OTerm::Lam(_, _) | OTerm::Loop(_) => unreachable!(),
                }
            }
        }
    }
    Ok(())
}

/// Compile a Blind TIPL AST into a compressed pure-beta Church CPS Limb tape (`--opt`) and width `W`.
pub fn blind_nodes_to_limb_nodes_opt(nodes: &[BlindNode]) -> Result<(Vec<limb_codec::Node>, usize), InteropError> {
    let width = validate_and_width(nodes)?;
    let mut comp = OptCompiler { width, next_id: 0 };
    let params = comp.fresh_n(width + 1)?;
    let k_id = params[width];
    let mut env: Vec<RegVal> = (0..width).map(|i| RegVal::Atom(Atom::plain(params[i]))).collect();
    let inner = comp.compile_seq(nodes, &mut env, |this, fin| {
        let args: Result<Vec<_>, _> = fin.iter().map(|rv| this.mat(rv)).collect();
        Ok(oapps(oref(k_id), args?))
    })?;
    let mut term = olams(&params, inner);
    let counts = count_helpers(&term);
    let (mut inline, mut bound, mut let_helpers) = ([false; 6], [None; 6], Vec::new());
    for h in [Helper::Succ, Helper::Add, Helper::Pred] {
        let (hi, c) = (h as usize, counts[h as usize]);
        if c == 0 { continue; }
        if matches!((h, c), (Helper::Add, 1..=2) | (Helper::Succ | Helper::Pred, 1)) {
            inline[hi] = true;
        } else {
            let hid = comp.fresh()?; bound[hi] = Some(hid); let_helpers.push((h, hid));
        }
    }
    comp.rewrite_helpers(&mut term, &inline, &bound)?;
    for (h, hid) in let_helpers.into_iter().rev() { let def = comp.build_helper(h)?; term = oapp(olam(hid, term), def); }
    let mut out = Vec::new();
    emit_oterm(&term, comp.next_id as usize, &mut out)?;
    Ok((out, width))
}
