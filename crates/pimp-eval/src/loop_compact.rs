//! Width-reduction & TIPL compaction passes (Passes 1–5 + `Blind v3.0.2` post-compaction).
//! Zero floats (`0` floats). `wasm32`-clean.

use crate::blind_fuse::{canonicalize_nodes, map_nodes, map_row, mentions_var, row_vars};
use blind_bigint::Nat;
use blind_codec::{Node as BNode, Row};
use blind_core::hierarchy::reduce_l1_to_l0;
use blind_core::l0::fuse_relays;
use blind_ir::{
    lower_tree, ops_commute, prime_normalize_l0, prune_cone_dead_ops, CompactOp, RegionIr,
    MAX_PRUNE_VARS,
};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::sync::Arc;

const MAX_PASS4_ITERS: usize = 32;

pub(crate) fn ord_row(s: Vec<u32>, t: Vec<u32>) -> BNode {
    BNode::Ordinary(Row::new(s, vec![], t))
}

pub(crate) fn collect_all_regs(nodes: &[BNode], out: &mut BTreeSet<u32>) {
    for n in nodes {
        let r = match n { BNode::Ordinary(r) => r, BNode::Call { header, .. } => header };
        out.extend(row_vars(r));
        if let BNode::Call { body, .. } = n { collect_all_regs(body, out); }
    }
}

/// Pin any unmentioned required registers using at most ONE shared `zero_pin` register.
pub(crate) fn pin_unmentioned_regs(nodes: &mut Vec<BNode>, required: &[u32], nr: &mut u32) {
    let mut zpin: Option<u32> = None;
    for &r in required {
        if !mentions_var(nodes, r) {
            let z = *zpin.get_or_insert_with(|| { let id = *nr; *nr += 1; id });
            nodes.push(ord_row(vec![r, z], vec![]));
        }
    }
}

/// Flat L0 cone dead-op pruning (shared by `blind_fuse` and `loop_compact`).
pub(crate) fn cone_prune_flat(nodes: &mut Vec<BNode>) -> bool {
    if nodes.is_empty() || !nodes.iter().all(|n| matches!(n, BNode::Ordinary(_))) { return false; }
    let (mut orig, mut map, mut ops) = (Vec::new(), HashMap::new(), Vec::with_capacity(nodes.len()));
    for n in nodes.iter() {
        let BNode::Ordinary(r) = n else { unreachable!() };
        let mut reg = |v: u32| *map.entry(v).or_insert_with(|| { let id = orig.len() as u32; orig.push(v); id });
        ops.push(CompactOp::from_slices(
            &r.sources.iter().map(|&v| reg(v)).collect::<Vec<_>>(),
            &r.guards.iter().map(|&v| reg(v)).collect::<Vec<_>>(),
            &r.targets.iter().map(|&v| reg(v)).collect::<Vec<_>>(),
        ));
    }
    if orig.len() > MAX_PRUNE_VARS { return false; }
    let rep = prune_cone_dead_ops(&ops, orig.len());
    if !rep.complete || rep.dead_op_indices.is_empty() { return false; }
    *nodes = rep.ops.iter().map(|op| {
        BNode::Ordinary(map_row(op.src_slice(), op.guard_slice(), op.target_slice(), &|v| orig[v as usize]))
    }).collect();
    true
}

// --- Pass 1 helper: conserved-invariant check (guard-only OR ping-pong with untouched zero bak) ---
fn count_var_occurrences(nodes: &[BNode], v: u32) -> usize {
    nodes.iter().map(|n| {
        let r = match n { BNode::Ordinary(r) => r, BNode::Call { header, .. } => header };
        let here = row_vars(r).filter(|&x| x == v).count();
        here + match n { BNode::Call { body, .. } => count_var_occurrences(body, v), _ => 0 }
    }).sum()
}

pub(crate) fn is_conserved_var(nodes: &[BNode], lv: u32, zero_args: &HashSet<u32>) -> bool {
    fn walk(nodes: &[BNode], lv: u32, zero_args: &HashSet<u32>, baks: &mut HashMap<u32, usize>) -> bool {
        let mut i = 0;
        while i < nodes.len() {
            match &nodes[i] {
                BNode::Ordinary(r1) => {
                    if r1.sources.as_slice() == [lv] && r1.guards.is_empty() && !r1.targets.contains(&lv) {
                        if let Some(BNode::Ordinary(r2)) = nodes.get(i + 1) {
                            if r2.sources.len() == 1 && r2.guards.is_empty()
                                && r2.targets.as_slice() == [lv] && r1.targets.contains(&r2.sources[0])
                            {
                                let bak = r2.sources[0];
                                if bak != lv && zero_args.contains(&bak) {
                                    *baks.entry(bak).or_insert(0) += 1;
                                    i += 2;
                                    continue;
                                }
                            }
                        }
                        return false;
                    }
                    if r1.sources.contains(&lv) || r1.targets.contains(&lv) { return false; }
                    i += 1;
                }
                BNode::Call { header, body } => {
                    if header.sources.contains(&lv) || header.targets.contains(&lv) || !walk(body, lv, zero_args, baks) {
                        return false;
                    }
                    i += 1;
                }
            }
        }
        true
    }
    let mut baks = HashMap::new();
    walk(nodes, lv, zero_args, &mut baks)
        && baks.into_iter().all(|(bak, pairs)| count_var_occurrences(nodes, bak) == pairs * 2)
}

// --- Pass 2: Forward must_zero analysis (fixpoint over Call bodies) + dead op elimination ---
fn call_loop_must_zero(header: &Row, body: &[BNode], mz_entry: &HashSet<u32>) -> HashSet<u32> {
    let mut mz_loop = mz_entry.clone();
    for &t in &header.targets { mz_loop.remove(&t); }
    loop {
        let mut after = mz_loop.clone();
        for b in body { step_must_zero(b, &mut after); }
        let prev = mz_loop.len();
        mz_loop.retain(|v| after.contains(v));
        if mz_loop.len() == prev { return mz_loop; }
    }
}

pub(crate) fn step_must_zero(node: &BNode, mz: &mut HashSet<u32>) {
    match node {
        BNode::Ordinary(r) => {
            if r.sources.iter().chain(&r.guards).any(|v| mz.contains(v)) { return; }
            for &t in &r.targets { mz.remove(&t); }
            let uncond_1 = r.guards.is_empty() && (r.sources.len() == 1 || (r.sources.len() == 2 && r.sources[0] == r.sources[1]));
            if uncond_1 && !r.targets.contains(&r.sources[0]) { mz.insert(r.sources[0]); }
        }
        BNode::Call { header, body } => {
            if header.sources.iter().chain(&header.guards).any(|v| mz.contains(v)) { return; }
            let mut mz_out = call_loop_must_zero(header, body, mz);
            if header.guards.is_empty() && !header.sources.is_empty() {
                let timer = header.sources[0];
                if !mentions_var(body, timer) && !header.targets.contains(&timer) { mz_out.insert(timer); }
            }
            *mz = mz_out;
        }
    }
}

fn mz_timeline(nodes: &[BNode], mz_init: &HashSet<u32>) -> (Vec<HashSet<u32>>, HashSet<u32>) {
    let (mut before, mut cur) = (Vec::with_capacity(nodes.len()), mz_init.clone());
    for n in nodes { before.push(cur.clone()); step_must_zero(n, &mut cur); }
    (before, cur)
}

fn elim_dead_ops(nodes: &mut Vec<BNode>, mz_init: &HashSet<u32>) -> bool {
    let (mut mz, mut out, mut changed) = (mz_init.clone(), Vec::with_capacity(nodes.len()), false);
    for node in nodes.drain(..) {
        match node {
            BNode::Ordinary(r) => {
                if r.sources.iter().chain(&r.guards).any(|v| mz.contains(v)) { changed = true; continue; }
                let n = BNode::Ordinary(r);
                step_must_zero(&n, &mut mz);
                out.push(n);
            }
            BNode::Call { header, mut body } => {
                if header.sources.iter().chain(&header.guards).any(|v| mz.contains(v)) { changed = true; continue; }
                let mz_loop = call_loop_must_zero(&header, &body, &mz);
                changed |= elim_dead_ops(&mut body, &mz_loop);
                let n = BNode::Call { header, body };
                step_must_zero(&n, &mut mz);
                out.push(n);
            }
        }
    }
    *nodes = out;
    changed
}

// --- Pass 3: Conflict-free topological epilogue commit ---
pub(crate) fn emit_epilogue_commit(
    em: &mut Vec<BNode>, state_regs: &[u32], next_regs: &[u32],
    inv_regs: &HashSet<u32>, stop_raw: Option<u32>, nr: &mut u32,
) {
    let mut all_regs = BTreeSet::new();
    collect_all_regs(em, &mut all_regs);
    all_regs.extend(state_regs.iter().chain(next_regs).chain(inv_regs).chain(stop_raw.iter()).copied());
    let mut boundary_in: HashSet<u32> = state_regs.iter().chain(inv_regs).chain(stop_raw.iter()).copied().collect();
    let mz_init: HashSet<u32> = all_regs.iter().copied().filter(|r| !boundary_in.contains(r)).collect();
    let (_, mut mz_end) = mz_timeline(em, &mz_init);
    boundary_in.clear();
    let (mut pending, mut keep_pre) = (Vec::new(), inv_regs.clone());
    for (&s_reg, &n_reg) in state_regs.iter().zip(next_regs) {
        if n_reg == s_reg { keep_pre.insert(s_reg); } else { keep_pre.insert(n_reg); pending.push((n_reg, s_reg)); }
    }
    if let Some(sr) = stop_raw {
        if !pending.iter().any(|&(_, dst)| dst == sr) { keep_pre.insert(sr); }
    }
    for r in all_regs {
        if !keep_pre.contains(&r) && !mz_end.contains(&r) { em.push(ord_row(vec![r], vec![])); mz_end.insert(r); }
    }
    while !pending.is_empty() {
        let srcs: HashSet<u32> = pending.iter().map(|&(s, _)| s).collect();
        if let Some(pos) = pending.iter().position(|&(_, d)| !srcs.contains(&d)) {
            let (s, d) = pending.remove(pos);
            em.push(ord_row(vec![s], vec![d]));
        } else {
            let tmp = *nr; *nr += 1;
            let (s0, d0) = pending[0];
            em.push(ord_row(vec![s0], vec![tmp]));
            pending[0] = (tmp, d0);
        }
    }
}

// --- Pass 4: Intra-pass relay fusion + commuting sink/hoist + backward dst-coalescing ---
fn nodes_commute(a: &BNode, b: &BNode) -> bool {
    if let (BNode::Ordinary(ra), BNode::Ordinary(rb)) = (a, b) {
        if ra.sources.len() <= 2 && ra.guards.len() <= 2 && ra.targets.len() <= 2
            && rb.sources.len() <= 2 && rb.guards.len() <= 2 && rb.targets.len() <= 2
        {
            return ops_commute(
                &CompactOp::from_slices(&ra.sources, &ra.guards, &ra.targets),
                &CompactOp::from_slices(&rb.sources, &rb.guards, &rb.targets),
            );
        }
    }
    let (mut va, mut vb) = (BTreeSet::new(), BTreeSet::new());
    collect_all_regs(std::slice::from_ref(a), &mut va);
    collect_all_regs(std::slice::from_ref(b), &mut vb);
    va.is_disjoint(&vb)
}

fn try_relay_fuse_once(nodes: &mut Vec<BNode>, mz_before: &[HashSet<u32>]) -> bool {
    let len = nodes.len();
    for c in 1..len {
        let BNode::Ordinary(rc) = &nodes[c] else { continue };
        if rc.sources.len() != 1 || !rc.guards.is_empty() || rc.targets.contains(&rc.sources[0]) { continue; }
        let r = rc.sources[0];
        if let BNode::Ordinary(rp) = &nodes[c - 1] {
            if rp.sources.len() == 1 && rp.guards.is_empty() && rp.targets.as_slice() == [r]
                && rc.targets.as_slice() == [rp.sources[0]] && mz_before[c - 1].contains(&r)
            {
                nodes.remove(c); nodes.remove(c - 1); return true;
            }
        }
        for p in (0..c).rev() {
            if p + 1 < c && mentions_var(&nodes[p + 1..c], r) { break; }
            let BNode::Ordinary(rp) = &nodes[p] else { continue };
            if !rp.targets.contains(&r) || rp.sources.contains(&r) || rp.guards.contains(&r) || !mz_before[p].contains(&r) { continue; }
            let mut new_tgts: Vec<u32> = rp.targets.iter().copied().filter(|&t| t != r).collect();
            if rc.targets.iter().any(|t| new_tgts.contains(t) || rp.sources.contains(t) || rp.guards.contains(t)) { continue; }
            new_tgts.extend(rc.targets.iter().copied());
            if new_tgts.len() > 2 { continue; }
            let Some(s) = ((p + 1)..=c).find(|&s| {
                ((p + 1)..s).all(|k| nodes_commute(&nodes[p], &nodes[k]))
                    && (s..c).all(|k| nodes_commute(&nodes[c], &nodes[k]))
            }) else { continue };
            let fused = BNode::Ordinary(Row::new(rp.sources.clone(), rp.guards.clone(), new_tgts));
            let mut rebuilt = Vec::with_capacity(len - 1);
            rebuilt.extend_from_slice(&nodes[..p]);
            rebuilt.extend_from_slice(&nodes[p + 1..s]);
            rebuilt.push(fused);
            rebuilt.extend_from_slice(&nodes[s..c]);
            rebuilt.extend_from_slice(&nodes[c + 1..]);
            *nodes = rebuilt;
            return true;
        }
    }
    false
}

fn try_backward_dst_coalesce_once(nodes: &mut Vec<BNode>, mz_before: &[HashSet<u32>]) -> bool {
    for c in 1..nodes.len() {
        let BNode::Ordinary(rc) = &nodes[c] else { continue };
        if rc.sources.len() != 1 || !rc.guards.is_empty() || rc.targets.len() != 1 { continue; }
        let (r, d) = (rc.sources[0], rc.targets[0]);
        if r == d { continue; }
        let (mut first_p, mut saw_write, mut ok) = (None, false, true);
        for k in (0..c).rev() {
            if mentions_var(&nodes[k..=k], d) { ok = false; break; }
            if mentions_var(&nodes[k..=k], r) {
                let BNode::Ordinary(rk) = &nodes[k] else { ok = false; break; };
                if rk.sources.contains(&r) || rk.guards.contains(&r) || !rk.targets.contains(&r) { ok = false; break; }
                saw_write = true;
            }
            if mz_before[k].contains(&r) { if saw_write { first_p = Some(k); } break; }
        }
        let Some(fp) = ok.then_some(first_p).flatten() else { continue };
        for n in &mut nodes[fp..c] {
            if let BNode::Ordinary(rk) = n { for t in &mut rk.targets { if *t == r { *t = d; } } }
        }
        nodes.remove(c);
        return true;
    }
    false
}

fn compact_pass4(nodes: &mut Vec<BNode>, mz_init: &HashSet<u32>) {
    for _ in 0..MAX_PASS4_ITERS {
        let mut changed = elim_dead_ops(nodes, mz_init);
        let (mz_before, _) = mz_timeline(nodes, mz_init);
        changed |= try_relay_fuse_once(nodes, &mz_before) || try_backward_dst_coalesce_once(nodes, &mz_before);
        if !changed { break; }
    }
    let mut mz = mz_init.clone();
    for node in nodes.iter_mut() {
        if let BNode::Call { header, body } = node {
            let mz_loop = call_loop_must_zero(header, body, &mz);
            compact_pass4(body, &mz_loop);
        }
        step_must_zero(node, &mut mz);
    }
}

// --- Pass 5: Liveness-based scratch coloring (top-level & Call-local) ---
fn greedy_color_scratch(nodes: &mut [BNode], candidates: &[u32], mz_init: &HashSet<u32>) {
    if candidates.len() <= 1 { return; }
    let (mz_before, mz_end) = mz_timeline(nodes, mz_init);
    let eligible: Vec<u32> = candidates.iter().copied().filter(|v| mz_init.contains(v) && mz_end.contains(v)).collect();
    let mut active: HashMap<u32, Vec<usize>> = HashMap::new();
    for &v in &eligible {
        let ops = (0..nodes.len()).filter(|&i| {
            let mz_after = mz_before.get(i + 1).unwrap_or(&mz_end);
            mentions_var(&nodes[i..=i], v) || !mz_before[i].contains(&v) || !mz_after.contains(&v)
        }).collect();
        active.insert(v, ops);
    }
    let mut classes: Vec<(u32, Vec<usize>)> = Vec::new();
    let mut rename: HashMap<u32, u32> = HashMap::new();
    for &v in &eligible {
        let v_ops = &active[&v];
        if let Some((rep, cls_ops)) = classes.iter_mut().find(|(_, ops)| {
            let (mut a, mut b) = (0, 0);
            while a < ops.len() && b < v_ops.len() {
                if ops[a] == v_ops[b] { return false; }
                if ops[a] < v_ops[b] { a += 1; } else { b += 1; }
            }
            true
        }) {
            cls_ops.extend_from_slice(v_ops); cls_ops.sort_unstable(); cls_ops.dedup(); rename.insert(v, *rep);
        } else {
            classes.push((v, v_ops.clone()));
        }
    }
    if !rename.is_empty() {
        let mapped = map_nodes(nodes, &|v| rename.get(&v).copied().unwrap_or(v));
        for (dst, src) in nodes.iter_mut().zip(mapped) { *dst = src; }
    }
}

fn color_scratch_recursive(nodes: &mut [BNode], outer_fixed: &HashSet<u32>, mz_init: &HashSet<u32>, enclosing: &BTreeSet<u32>) {
    let mut all = BTreeSet::new();
    collect_all_regs(nodes, &mut all);
    let cands: Vec<u32> = all.iter().copied().filter(|v| !outer_fixed.contains(v)).collect();
    greedy_color_scratch(nodes, &cands, mz_init);
    let mut all_now = enclosing.clone();
    collect_all_regs(nodes, &mut all_now);
    let mut mz = mz_init.clone();
    for idx in 0..nodes.len() {
        let mut outside = outer_fixed.clone();
        for (j, other) in nodes.iter().enumerate() {
            if j != idx { let mut ov = BTreeSet::new(); collect_all_regs(std::slice::from_ref(other), &mut ov); outside.extend(ov); }
        }
        if let BNode::Call { header, body } = &mut nodes[idx] {
            outside.extend(row_vars(header));
            let mz_loop = call_loop_must_zero(header, body, &mz);
            color_scratch_recursive(body, &outside, &mz_loop, &all_now);
            let mut call_regs = BTreeSet::new();
            call_regs.extend(row_vars(header));
            collect_all_regs(body, &mut call_regs);
            let local_s: Vec<u32> = call_regs.iter().copied().filter(|v| !outside.contains(v) && mz_loop.contains(v)).collect();
            let hosts: Vec<u32> = all_now.iter().copied().filter(|v| mz.contains(v) && !call_regs.contains(v)).collect();
            if !local_s.is_empty() && !hosts.is_empty() {
                let hmap: HashMap<u32, u32> = local_s.into_iter().zip(hosts).collect();
                *body = map_nodes(body, &|v| hmap.get(&v).copied().unwrap_or(v));
            }
        }
        step_must_zero(&nodes[idx], &mut mz);
    }
}

/// Run Passes 2, 4, 5, and final dead-op cleanup on `nodes` given `boundary_live` registers.
pub(crate) fn compact_loop_nodes(nodes: &mut Vec<BNode>, boundary_live: &HashSet<u32>) {
    let mk_mz = |ns: &[BNode]| -> (BTreeSet<u32>, HashSet<u32>) {
        let mut all = BTreeSet::new();
        collect_all_regs(ns, &mut all);
        let mz = all.iter().copied().filter(|r| !boundary_live.contains(r)).collect();
        (all, mz)
    };
    let (_, mz1) = mk_mz(nodes);
    compact_pass4(nodes, &mz1);
    let (all2, mz2) = mk_mz(nodes);
    color_scratch_recursive(nodes, boundary_live, &mz2, &all2);
    let (_, mz3) = mk_mz(nodes);
    elim_dead_ops(nodes, &mz3);
}

// --- Blind v3.0.2 Post-Compaction Pipeline ---
pub(crate) struct CompactedPlan {
    pub ir: Arc<RegionIr>, pub nodes: Vec<BNode>, pub params: Vec<Option<usize>>,
    pub consts: Vec<(usize, Nat)>, pub stop_var: Option<usize>, pub outputs: Vec<usize>,
}

fn ops_to_nodes(ops: &[CompactOp]) -> Vec<BNode> {
    ops.iter().map(|op| BNode::Ordinary(Row::new(op.src_slice().to_vec(), op.guard_slice().to_vec(), op.target_slice().to_vec()))).collect()
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn post_compact_blind_v3(
    ir: Arc<RegionIr>, nodes: Vec<BNode>, mut params: Vec<Option<usize>>,
    mut consts: Vec<(usize, Nat)>, mut stop_var: Option<usize>, mut outputs: Vec<usize>,
    mut state_canon: Vec<usize>,
) -> Option<CompactedPlan> {
    let mut flat_stage: Option<(Vec<CompactOp>, usize)> = ir.flat_ops().map(|ops| (ops.to_vec(), ir.width));
    let mut dirty = false;
    if flat_stage.is_none() && ir.has_calls && ir.depth == 1 {
        if let Some(red) = reduce_l1_to_l0(&ir) {
            if red.is_exact_one_pass() {
                let mut np = vec![None; red.flat_width];
                for (ov, p) in params.iter().enumerate() { if p.is_some() { np[red.orig_to_flat[ov]] = *p; } }
                params = np;
                consts = consts.into_iter().map(|(r, v)| (red.orig_to_flat[r], v)).collect();
                stop_var = stop_var.map(|r| red.orig_to_flat[r]);
                outputs = outputs.into_iter().map(|r| red.orig_to_flat[r]).collect();
                state_canon = state_canon.into_iter().map(|r| red.orig_to_flat[r]).collect();
                flat_stage = Some((red.flat_ops, red.flat_width));
                dirty = true;
            }
        }
    }
    if let Some((mut ops, w)) = flat_stage {
        let mut sentinel = vec![Nat::ZERO; w];
        for (r, p) in params.iter().enumerate() { if p.is_some() { sentinel[r] = Nat::ONE; } }
        for &r in state_canon.iter().chain(&outputs).chain(&stop_var) { if r < w { sentinel[r] = Nat::ONE; } }
        for (r, v) in &consts { if *r < w { sentinel[*r] = v.clone(); } }
        let rf = fuse_relays(&ops, w, &sentinel);
        if rf.verified_parity && rf.fused_ops.len() < ops.len() { ops = rf.fused_ops; dirty = true; }
        let snf = prime_normalize_l0(&ops, w);
        if snf.is_strictly_reduced() || snf.ops.len() < ops.len() {
            ops = snf.ops.iter().map(|op| {
                let map = |xs: &[u32]| xs.iter().map(|&v| snf.canonical_to_orig[v as usize]).collect::<Vec<_>>();
                CompactOp::from_slices(&map(op.src_slice()), &map(op.guard_slice()), &map(op.target_slice()))
            }).collect();
            dirty = true;
        }
        if w <= MAX_PRUNE_VARS {
            let rep = prune_cone_dead_ops(&ops, w);
            if rep.complete && !rep.dead_op_indices.is_empty() { ops = rep.ops; dirty = true; }
        }
        if dirty {
            let mut new_nodes = ops_to_nodes(&ops);
            let mut req: Vec<u32> = state_canon.iter().chain(&outputs).chain(&stop_var).map(|&r| r as u32).collect();
            req.sort_unstable(); req.dedup();
            let mut nr = w as u32;
            pin_unmentioned_regs(&mut new_nodes, &req, &mut nr);
            let (canon_nodes, var_map) = canonicalize_nodes(&new_nodes);
            let new_ir = lower_tree(&canon_nodes).ok()?;
            let mut new_params = vec![None; new_ir.width];
            for (r, p) in params.into_iter().enumerate() {
                if let (Some(slot), Some(&cr)) = (p, var_map.get(&(r as u32))) { new_params[cr as usize] = Some(slot); }
            }
            let new_consts = consts.into_iter().filter_map(|(r, v)| var_map.get(&(r as u32)).map(|&cr| (cr as usize, v))).collect();
            let new_stop = match stop_var { None => None, Some(r) => Some(*var_map.get(&(r as u32))? as usize) };
            let new_outs = outputs.into_iter().map(|r| var_map.get(&(r as u32)).map(|&cr| cr as usize)).collect::<Option<_>>()?;
            return Some(CompactedPlan { ir: new_ir, nodes: canon_nodes, params: new_params, consts: new_consts, stop_var: new_stop, outputs: new_outs });
        }
    }
    Some(CompactedPlan { ir, nodes, params, consts, stop_var, outputs })
}
