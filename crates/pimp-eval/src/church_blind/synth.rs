//! Blind AST register allocator, SSA primitive emitters, and canonicalizer for `church_blind`.
//! Zero floats (`0` floats). `wasm32`-clean.

use blind_codec::{Node as BlindNode, Row};
use std::collections::HashMap;

#[derive(Clone)]
pub(crate) enum GuardCond { False, Pos(Vec<u32>) }

pub(crate) enum MatExpr { Zero, Reg(u32), Sum(Vec<u32>) }

pub(crate) enum CondArm { Zero, Reg(u32), Add(u32, u32) }

pub(crate) struct Synth {
    next_reg: u32,
    tmp1: Option<u32>,
    tmp2: Option<u32>,
}

impl Synth {
    pub fn new(width: u32) -> Self { Self { next_reg: width, tmp1: None, tmp2: None } }
    pub fn alloc(&mut self) -> Option<u32> {
        let r = self.next_reg;
        self.next_reg = r.checked_add(1)?;
        Some(r)
    }
    pub fn tmp1(&mut self) -> Option<u32> {
        if let Some(r) = self.tmp1 { return Some(r); }
        let r = self.alloc()?;
        self.tmp1 = Some(r);
        Some(r)
    }
    fn tmp2(&mut self) -> Option<u32> {
        if let Some(r) = self.tmp2 { return Some(r); }
        let r = self.alloc()?;
        self.tmp2 = Some(r);
        Some(r)
    }
    pub fn ord(out: &mut Vec<BlindNode>, s: &[u32], g: &[u32], t: &[u32]) {
        out.push(BlindNode::Ordinary(Row::new(s, g, t)));
    }
    pub fn copy_add(&mut self, out: &mut Vec<BlindNode>, src: u32, dst: u32) -> Option<()> {
        let t1 = self.tmp1()?;
        let scratch = if dst == t1 { self.tmp2()? } else { t1 };
        Self::ord(out, &[src], &[], &[dst, scratch]);
        Self::ord(out, &[scratch], &[], &[src]);
        Some(())
    }
    pub fn mat_into(&mut self, out: &mut Vec<BlindNode>, mat: &MatExpr, dst: u32) -> Option<()> {
        match mat {
            MatExpr::Zero => Some(()),
            MatExpr::Reg(r) => self.copy_add(out, *r, dst),
            MatExpr::Sum(rs) => { for &r in rs { self.copy_add(out, r, dst)?; } Some(()) }
        }
    }
    pub fn arm_into(&mut self, out: &mut Vec<BlindNode>, arm: &CondArm, dst: u32) -> Option<()> {
        match *arm {
            CondArm::Zero => Some(()),
            CondArm::Reg(r) => self.copy_add(out, r, dst),
            CondArm::Add(a, b) => { self.copy_add(out, a, dst)?; self.copy_add(out, b, dst) }
        }
    }
    pub fn emit_cond(&mut self, out: &mut Vec<BlindNode>, cond: &GuardCond, t_arm: &CondArm, e_arm: &CondArm, dst: u32) -> Option<()> {
        let GuardCond::Pos(g) = cond else { return self.arm_into(out, e_arm, dst); };
        match (t_arm, e_arm) {
            (CondArm::Zero, CondArm::Reg(vs)) => {
                self.copy_add(out, *vs, dst)?;
                Self::ord(out, &[dst], g, &[]);
            }
            (CondArm::Reg(dv), CondArm::Zero) => {
                let t = self.tmp1()?;
                self.copy_add(out, *dv, t)?;
                Self::ord(out, &[t], g, &[dst]);
                Self::ord(out, &[t], &[], &[]);
            }
            (CondArm::Add(vt, dv), CondArm::Reg(vt2)) if vt == vt2 => {
                let t = self.tmp1()?;
                self.copy_add(out, *vt, dst)?;
                self.copy_add(out, *dv, t)?;
                Self::ord(out, &[t], g, &[dst]);
                Self::ord(out, &[t], &[], &[]);
            }
            _ => {
                let t = self.tmp1()?;
                self.arm_into(out, e_arm, dst)?;
                Self::ord(out, &[dst], g, &[]);
                self.arm_into(out, t_arm, t)?;
                Self::ord(out, &[t], g, &[dst]);
                Self::ord(out, &[t], &[], &[]);
            }
        }
        Some(())
    }
    pub fn guard_reg(&mut self, mat: &MatExpr, out: &mut Vec<BlindNode>, temps: &mut Vec<u32>) -> Option<Option<u32>> {
        match mat {
            MatExpr::Zero => Some(None),
            MatExpr::Reg(r) => Some(Some(*r)),
            MatExpr::Sum(_) => { let g = self.alloc()?; self.mat_into(out, mat, g)?; temps.push(g); Some(Some(g)) }
        }
    }
    pub fn emit_finish(&mut self, slots: &[u32], mats: &[MatExpr], temps: &[u32], out: &mut Vec<BlindNode>) -> Option<()> {
        let (mut out_regs, mut keep) = (Vec::with_capacity(slots.len()), Vec::with_capacity(slots.len()));
        for (&slot, mat) in slots.iter().zip(mats) {
            if matches!(mat, MatExpr::Reg(r) if *r == slot) {
                keep.push(true); out_regs.push(None);
            } else {
                keep.push(false);
                if matches!(mat, MatExpr::Zero) { out_regs.push(None); }
                else { let o = self.alloc()?; self.mat_into(out, mat, o)?; out_regs.push(Some(o)); }
            }
        }
        for (&slot, &k) in slots.iter().zip(&keep) { if !k { Self::ord(out, &[slot], &[], &[]); } }
        for &t in temps { Self::ord(out, &[t], &[], &[]); }
        for (&slot, &o_opt) in slots.iter().zip(&out_regs) { if let Some(o) = o_opt { Self::ord(out, &[o], &[], &[slot]); } }
        Some(())
    }
}

pub(crate) fn canonicalize_blind_nodes(nodes: &[BlindNode]) -> (Vec<BlindNode>, Vec<usize>) {
    fn intern(v: u32, map: &mut HashMap<u32, u32>, order: &mut Vec<usize>) {
        if let std::collections::hash_map::Entry::Vacant(e) = map.entry(v) {
            e.insert(order.len() as u32);
            order.push(v as usize);
        }
    }
    fn collect(nodes: &[BlindNode], map: &mut HashMap<u32, u32>, order: &mut Vec<usize>) {
        for node in nodes {
            let row = match node { BlindNode::Ordinary(r) => r, BlindNode::Call { header, .. } => header };
            for &v in row.sources.iter().chain(&row.guards).chain(&row.targets) { intern(v, map, order); }
            if let BlindNode::Call { body, .. } = node { collect(body, map, order); }
        }
    }
    fn remap_row(r: &Row, map: &HashMap<u32, u32>) -> Row {
        Row {
            sources: r.sources.iter().map(|v| map[v]).collect(),
            guards: r.guards.iter().map(|v| map[v]).collect(),
            targets: r.targets.iter().map(|v| map[v]).collect(),
        }
    }
    fn remap(nodes: &[BlindNode], map: &HashMap<u32, u32>) -> Vec<BlindNode> {
        nodes.iter().map(|node| match node {
            BlindNode::Ordinary(r) => BlindNode::Ordinary(remap_row(r, map)),
            BlindNode::Call { header, body } => BlindNode::Call { header: remap_row(header, map), body: remap(body, map) },
        }).collect()
    }
    let (mut map, mut order) = (HashMap::new(), Vec::new());
    collect(nodes, &mut map, &mut order);
    (remap(nodes, &map), order)
}
