/-!
# Pimp First-Order Loop Fusion & 4-Phase TIPL Register Lowering Soundness (`Pimp.LoopFuse`)

Machine-checked zero-`sorry`, zero-Mathlib, zero-custom-axiom proofs of the functional TIPL
register-machine simulation underlying `crates/pimp-eval/src/loop_fuse.rs`:
- Functional TIPL register primitives: `RegState`, `drainReg`, `moveReg`, `splitReg`,
  `drainList`, `movePairs`, `splitTriples`.
- 4-phase invariant-preserving, scratch-draining loop step (`fusedStep`) and simulation
  invariant (`Sim cfg inv s abs`).
- `fused_single_pass_sim`: single fused pass preserves `Sim` and advances abstract state.
- `fused_iter_sim`: `n`-fold unguarded loop iteration simulation.
- `fused_bounded_guard_sim`: bounded guarded `for (limit) while (guard > 0)` simulation.
- `fused_firstZeroAt_iff`: exact halting-step (`firstZeroAt`) equivalence for unbounded `while`.
- `fused_never_zero_iff`: exact non-termination (`neverZero`) equivalence for unbounded `while`.
- `drain_elision_sound` (via `drainList_elide_zero`): eliding zero-valued registers from Phase 2 drains.
- `acyclic_tmp_elision_sound`: exact register-state equivalence of eliding Phase 1/3 `tmp` moves
  for acyclic `(src, dst)` register-copy schedules.
-/

namespace Pimp.LoopFuse

/-! ## Functional TIPL Register Model -/

/-- Functional TIPL register state mapping register index to its natural-number value. -/
abbrev RegState := Nat → Nat

/-- TIPL drain row `(r || )`: zeroes register `r` and leaves all other registers unchanged. -/
def drainReg (r : Nat) (s : RegState) : RegState :=
  fun x => if x = r then 0 else s x

/-- TIPL move/add row `(src || dst)`: transfers the full value of `src` into `dst`
    (no-op if `src = dst`). -/
def moveReg (src dst : Nat) (s : RegState) : RegState :=
  if src = dst then s
  else fun x =>
    if x = src then 0
    else if x = dst then s dst + s src
    else s x

/-- TIPL split/copy row `(src || d1, d2)`: drains `src` and adds its value to both `d1` and `d2`
    (assuming distinct `src, d1, d2`; general accumulation otherwise). -/
def splitReg (src d1 d2 : Nat) (s : RegState) : RegState :=
  let v := s src
  let s0 := drainReg src s
  fun x => s0 x + (if x = d1 then v else 0) + (if x = d2 then v else 0)

/-- Sequentially drain a list of registers. -/
def drainList : List Nat → RegState → RegState
  | [], s => s
  | r :: rs, s => drainList rs (drainReg r s)

/-- Sequentially execute a list of `(src, dst)` moves. -/
def movePairs : List (Nat × Nat) → RegState → RegState
  | [], s => s
  | (src, dst) :: ps, s => movePairs ps (moveReg src dst s)

/-- Sequentially execute a list of `(src, d1, d2)` splits. -/
def splitTriples : List (Nat × Nat × Nat) → RegState → RegState
  | [], s => s
  | (src, d1, d2) :: ts, s => splitTriples ts (splitReg src d1 d2 s)

/-- `n`-fold function iteration. -/
def iterFn {α : Type} : Nat → (α → α) → α → α
  | 0, _, x => x
  | n + 1, f, x => iterFn n f (f x)

/-- Bounded guarded iteration: executes up to `limit` steps while `guard x ≠ 0`. -/
def guardedIterFn {α : Type} : Nat → (α → Nat) → (α → α) → α → α
  | 0, _, _, x => x
  | limit + 1, guard, step, x =>
      if guard x = 0 then x
      else guardedIterFn limit guard step (step x)

/-- Exact first zero step of `guard` along iterates of `step` from `x`. -/
def firstZeroAt {α : Type} (guard : α → Nat) (step : α → α) (x : α) (k : Nat) : Prop :=
  (∀ j, j < k → guard (iterFn j step x) ≠ 0) ∧ guard (iterFn k step x) = 0

/-- Divergence / non-termination predicate: `guard` never reaches zero along iterates of `step`. -/
def neverZero {α : Type} (guard : α → Nat) (step : α → α) (x : α) : Prop :=
  ∀ k, guard (iterFn k step x) ≠ 0

/-! ## Elementary Register Lemmas -/

private theorem drainReg_self (r : Nat) (s : RegState) : drainReg r s r = 0 := by
  simp [drainReg]

private theorem drainReg_ne {r x : Nat} (hne : x ≠ r) (s : RegState) :
    drainReg r s x = s x := by
  simp [drainReg, hne]

private theorem drainReg_zero_eq {r : Nat} {s : RegState} (h0 : s r = 0) :
    drainReg r s = s := by
  funext x
  by_cases hx : x = r
  · subst hx; simp [drainReg, h0]
  · simp [drainReg, hx]

private theorem drainList_mem {rs : List Nat} {r : Nat} (hmem : r ∈ rs) (s : RegState) :
    drainList rs s r = 0 := by
  induction rs generalizing s with
  | nil => cases hmem
  | cons a as ih =>
    simp only [drainList]
    rcases List.mem_cons.mp hmem with rfl | htail
    · -- `r` was drained at head, remains 0 through `drainList as`
      have hstay : ∀ (ls : List Nat) (st : RegState), st r = 0 → drainList ls st r = 0 := by
        intro ls
        induction ls with
        | nil => intro st h; exact h
        | cons b bs ihb =>
          intro st h
          simp only [drainList]
          apply ihb
          by_cases hrb : r = b
          · subst hrb; exact drainReg_self r st
          · rw [drainReg_ne hrb]; exact h
      exact hstay as (drainReg r s) (drainReg_self r s)
    · exact ih htail (drainReg a s)

private theorem drainList_not_mem {rs : List Nat} {r : Nat} (hnot : r ∉ rs) (s : RegState) :
    drainList rs s r = s r := by
  induction rs generalizing s with
  | nil => rfl
  | cons a as ih =>
    have hne : r ≠ a := fun h => hnot (by simp [h])
    have hnot' : r ∉ as := fun h => hnot (by simp [h])
    simp only [drainList]
    rw [ih hnot', drainReg_ne hne]

private theorem moveReg_src {src dst : Nat} (hne : src ≠ dst) (s : RegState) :
    moveReg src dst s src = 0 := by
  simp [moveReg, hne]

private theorem moveReg_dst {src dst : Nat} (hne : src ≠ dst) (s : RegState) :
    moveReg src dst s dst = s dst + s src := by
  have hne' : dst ≠ src := fun h => hne h.symm
  simp [moveReg, hne, hne']

private theorem moveReg_other {src dst x : Nat} (hs : x ≠ src) (hd : x ≠ dst) (s : RegState) :
    moveReg src dst s x = s x := by
  by_cases hsd : src = dst
  · simp [moveReg, hsd]
  · simp [moveReg, hsd, hs, hd]

private theorem movePairs_other {ps : List (Nat × Nat)} {x : Nat}
    (hs : ∀ p, p ∈ ps → x ≠ p.1) (hd : ∀ p, p ∈ ps → x ≠ p.2) (s : RegState) :
    movePairs ps s x = s x := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | mk src dst =>
      simp only [movePairs]
      rw [ih (fun q hq => hs q (by simp [hq])) (fun q hq => hd q (by simp [hq]))]
      exact moveReg_other (hs (src, dst) (by simp)) (hd (src, dst) (by simp)) s

private theorem movePairs_disjoint_apply (ps : List (Nat × Nat))
    (hsrc_nd : (ps.map Prod.fst).Nodup)
    (hdst_nd : (ps.map Prod.snd).Nodup)
    (hdisj : ∀ p, p ∈ ps → ∀ q, q ∈ ps → p.1 ≠ q.2)
    (s : RegState) :
    (∀ p, p ∈ ps → movePairs ps s p.1 = 0) ∧
    (∀ p, p ∈ ps → movePairs ps s p.2 = s p.2 + s p.1) ∧
    (∀ x, x ∉ ps.map Prod.fst → x ∉ ps.map Prod.snd → movePairs ps s x = s x) := by
  induction ps generalizing s with
  | nil =>
    exact ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ _ _ => rfl)⟩
  | cons p ps ih =>
    cases p with
    | mk src dst =>
      have hsrc_notin : src ∉ ps.map Prod.fst := (List.nodup_cons.mp hsrc_nd).1
      have hsrc_nd' : (ps.map Prod.fst).Nodup := (List.nodup_cons.mp hsrc_nd).2
      have hdst_notin : dst ∉ ps.map Prod.snd := (List.nodup_cons.mp hdst_nd).1
      have hdst_nd' : (ps.map Prod.snd).Nodup := (List.nodup_cons.mp hdst_nd).2
      have hdisj' : ∀ a, a ∈ ps → ∀ b, b ∈ ps → a.1 ≠ b.2 :=
        fun a ha b hb => hdisj a (by simp [ha]) b (by simp [hb])
      have hsd : src ≠ dst := hdisj (src, dst) (by simp) (src, dst) (by simp)
      have hsrc_not_dsts : src ∉ ps.map Prod.snd := by
        intro hmem
        rcases List.mem_map.mp hmem with ⟨q, hq, heq⟩
        exact hdisj (src, dst) (by simp) q (by simp [hq]) heq.symm
      have hdst_not_srcs : dst ∉ ps.map Prod.fst := by
        intro hmem
        rcases List.mem_map.mp hmem with ⟨q, hq, heq⟩
        exact hdisj q (by simp [hq]) (src, dst) (by simp) heq
      have hrec := ih hsrc_nd' hdst_nd' hdisj' (moveReg src dst s)
      simp only [movePairs]
      refine ⟨?_, ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | htail
        · rw [hrec.2.2 src hsrc_notin hsrc_not_dsts, moveReg_src hsd]
        · exact hrec.1 q htail
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | htail
        · rw [hrec.2.2 dst hdst_not_srcs hdst_notin, moveReg_dst hsd]
        · rw [hrec.2.1 q htail]
          have hq1_ne_src : q.1 ≠ src := fun h => hsrc_notin (List.mem_map.mpr ⟨q, htail, h⟩)
          have hq1_ne_dst : q.1 ≠ dst := hdisj q (by simp [htail]) (src, dst) (by simp)
          have hq2_ne_src : q.2 ≠ src := fun h => hsrc_not_dsts (List.mem_map.mpr ⟨q, htail, h⟩)
          have hq2_ne_dst : q.2 ≠ dst := fun h => hdst_notin (List.mem_map.mpr ⟨q, htail, h⟩)
          rw [moveReg_other hq2_ne_src hq2_ne_dst, moveReg_other hq1_ne_src hq1_ne_dst]
      · intro x hxs hxd
        have hx_ne_src : x ≠ src := fun h => hxs (by simp [h])
        have hx_ne_dst : x ≠ dst := fun h => hxd (by simp [h])
        have hxs' : x ∉ ps.map Prod.fst := fun h => hxs (by simp [h])
        have hxd' : x ∉ ps.map Prod.snd := fun h => hxd (by simp [h])
        rw [hrec.2.2 x hxs' hxd', moveReg_other hx_ne_src hx_ne_dst]

/-! ## 4-Phase Fused Loop Configuration & Simulation -/

/-- Register layout and 4-phase epilogue configuration for a fused TIPL loop body. -/
structure LoopFuseCfg where
  /-- State register indices `[s_0, ..., s_{m-1}]`. -/
  stateRegs : List Nat
  /-- Output registers `[next_0, ..., next_{m-1}]` holding next state after body execution. -/
  nextRegs : List Nat
  /-- Fresh temporary registers `[tmp_0, ..., tmp_{m-1}]` for Phase 1/3 snapshotting. -/
  tmpRegs : List Nat
  /-- Invariant registers `[inv_0, ..., inv_{p-1}]` (outer params / nonzero constants). -/
  invRegs : List Nat
  /-- Working copies `[use_0, ..., use_{p-1}]` fed to the loop body by prologue splits. -/
  useRegs : List Nat
  /-- Backup registers `[bak_0, ..., bak_{p-1}]` preserving invariants across the body. -/
  bakRegs : List Nat
  /-- All registers drained in Phase 2 (state registers + body scratch + `use` regs,
      disjoint from `tmpRegs`, `bakRegs`, and `invRegs`). -/
  drainRegs : List Nat

/-- Well-formedness of a 4-phase `LoopFuseCfg` register allocation. -/
structure ValidCfg (cfg : LoopFuseCfg) : Prop where
  len_next : cfg.nextRegs.length = cfg.stateRegs.length
  len_tmp : cfg.tmpRegs.length = cfg.stateRegs.length
  len_use : cfg.useRegs.length = cfg.invRegs.length
  len_bak : cfg.bakRegs.length = cfg.invRegs.length
  state_nd : cfg.stateRegs.Nodup
  next_nd : cfg.nextRegs.Nodup
  tmp_nd : cfg.tmpRegs.Nodup
  inv_nd : cfg.invRegs.Nodup
  bak_nd : cfg.bakRegs.Nodup
  state_disj_inv : ∀ r, r ∈ cfg.stateRegs → r ∉ cfg.invRegs
  tmp_disj_state : ∀ r, r ∈ cfg.tmpRegs → r ∉ cfg.stateRegs
  tmp_disj_next : ∀ r, r ∈ cfg.tmpRegs → r ∉ cfg.nextRegs
  tmp_disj_inv : ∀ r, r ∈ cfg.tmpRegs → r ∉ cfg.invRegs
  tmp_disj_bak : ∀ r, r ∈ cfg.tmpRegs → r ∉ cfg.bakRegs
  tmp_disj_drain : ∀ r, r ∈ cfg.tmpRegs → r ∉ cfg.drainRegs
  bak_disj_state : ∀ r, r ∈ cfg.bakRegs → r ∉ cfg.stateRegs
  bak_disj_next : ∀ r, r ∈ cfg.bakRegs → r ∉ cfg.nextRegs
  bak_disj_inv : ∀ r, r ∈ cfg.bakRegs → r ∉ cfg.invRegs
  bak_disj_drain : ∀ r, r ∈ cfg.bakRegs → r ∉ cfg.drainRegs
  inv_disj_drain : ∀ r, r ∈ cfg.invRegs → r ∉ cfg.drainRegs
  state_sub_drain : ∀ r, r ∈ cfg.stateRegs → r ∈ cfg.drainRegs

/-- 4-phase fused TIPL loop step:
    - **Prologue**: split each `inv_j` into `(use_j, bak_j)`.
    - **Body**: run `body` on the register state.
    - **Phase 1**: snapshot `next_i → tmp_i`.
    - **Phase 2**: drain all `drainRegs` (including old `stateRegs` and body scratch).
    - **Phase 3**: commit `tmp_i → state_i` and restore `bak_j → inv_j`. -/
def fusedStep (cfg : LoopFuseCfg) (body : RegState → RegState) (s : RegState) : RegState :=
  let prologue := (cfg.invRegs.zip (cfg.useRegs.zip cfg.bakRegs)).map (fun (i, (u, b)) => (i, u, b))
  let s1 := splitTriples prologue s
  let s2 := body s1
  let s3 := movePairs (cfg.nextRegs.zip cfg.tmpRegs) s2
  let s4 := drainList cfg.drainRegs s3
  let s5 := movePairs (cfg.tmpRegs.zip cfg.stateRegs) s4
  movePairs (cfg.bakRegs.zip cfg.invRegs) s5

/-- Simulation invariant `Sim cfg inv s abs`:
    - State register `i` holds `abs i`,
    - Invariant register `j` holds `inv j`,
    - Every other register is cleanly zero (`0`). -/
def Sim (cfg : LoopFuseCfg) (inv : Nat → Nat) (s : RegState) (abs : Nat → Nat) : Prop :=
  (∀ i (hi : i < cfg.stateRegs.length), s (cfg.stateRegs[i]'hi) = abs i) ∧
  (∀ j (hj : j < cfg.invRegs.length), s (cfg.invRegs[j]'hj) = inv j) ∧
  (∀ r, r ∉ cfg.stateRegs → r ∉ cfg.invRegs → s r = 0)

/-- Body specification for a fused loop pass: after the prologue splits, `body` computes
    `absStep i` in `nextRegs[i]`, preserves `bakRegs[j] = inv j`, leaves `tmpRegs` and `invRegs`
    at `0`, and leaves every register outside `drainRegs ∪ tmpRegs ∪ bakRegs ∪ invRegs` at `0`. -/
def BodySpec (cfg : LoopFuseCfg) (inv : Nat → Nat) (body : RegState → RegState)
    (absStep : (Nat → Nat) → (Nat → Nat)) : Prop :=
  ∀ (s : RegState) (abs : Nat → Nat),
    Sim cfg inv s abs →
    let prologue := (cfg.invRegs.zip (cfg.useRegs.zip cfg.bakRegs)).map (fun (i, (u, b)) => (i, u, b))
    let s2 := body (splitTriples prologue s)
    (∀ i (hi : i < cfg.nextRegs.length),
      s2 (cfg.nextRegs[i]'hi) = absStep abs i) ∧
    (∀ j (hj : j < cfg.bakRegs.length),
      s2 (cfg.bakRegs[j]'hj) = inv j) ∧
    (∀ r, r ∈ cfg.tmpRegs → s2 r = 0) ∧
    (∀ r, r ∈ cfg.invRegs → s2 r = 0) ∧
    (∀ r, r ∉ cfg.drainRegs → r ∉ cfg.tmpRegs → r ∉ cfg.bakRegs → r ∉ cfg.invRegs →
      r ∉ cfg.nextRegs → s2 r = 0)

private theorem mem_zip_fst {α β : Type} {l₁ : List α} {l₂ : List β}
    (hlen : l₁.length = l₂.length) :
    (l₁.zip l₂).map Prod.fst = l₁ := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a as ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.zip_cons_cons, List.map_cons]
      simp only [List.length_cons] at hlen
      rw [ih (by omega)]

private theorem mem_zip_snd {α β : Type} {l₁ : List α} {l₂ : List β}
    (hlen : l₁.length = l₂.length) :
    (l₁.zip l₂).map Prod.snd = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.zip_cons_cons, List.map_cons]
      simp only [List.length_cons] at hlen
      rw [ih (by omega)]

private theorem getElem_mem_zip {α β : Type} {l₁ : List α} {l₂ : List β}
    (i : Nat) (h1 : i < l₁.length) (h2 : i < l₂.length) :
    (l₁[i]'h1, l₂[i]'h2) ∈ l₁.zip l₂ := by
  induction l₁ generalizing l₂ i with
  | nil => simp at h1
  | cons a as ih =>
    cases l₂ with
    | nil => simp at h2
    | cons b bs =>
      cases i with
      | zero => simp
      | succ i' =>
        simp only [List.zip_cons_cons, List.getElem_cons_succ, List.mem_cons]
        exact Or.inr (ih i' (by simpa using h1) (by simpa using h2))

/-- **Theorem 1 (`fused_single_pass_sim`)**: A single 4-phase fused TIPL pass preserves the
    simulation invariant `Sim` and advances the abstract state by `absStep`. -/
theorem fused_single_pass_sim (cfg : LoopFuseCfg) (hcfg : ValidCfg cfg)
    (inv : Nat → Nat) (body : RegState → RegState) (absStep : (Nat → Nat) → (Nat → Nat))
    (hbody : BodySpec cfg inv body absStep)
    (s : RegState) (abs : Nat → Nat) (hsim : Sim cfg inv s abs) :
    Sim cfg inv (fusedStep cfg body s) (absStep abs) := by
  unfold fusedStep
  let prologue := (cfg.invRegs.zip (cfg.useRegs.zip cfg.bakRegs)).map (fun (i, (u, b)) => (i, u, b))
  let s2 := body (splitTriples prologue s)
  let p1 := cfg.nextRegs.zip cfg.tmpRegs
  let s3 := movePairs p1 s2
  let s4 := drainList cfg.drainRegs s3
  let p3s := cfg.tmpRegs.zip cfg.stateRegs
  let s5 := movePairs p3s s4
  let p3i := cfg.bakRegs.zip cfg.invRegs
  change Sim cfg inv (movePairs p3i s5) (absStep abs)
  have hspec := hbody s abs hsim
  have hlen_nt : cfg.nextRegs.length = cfg.tmpRegs.length := by
    rw [hcfg.len_next, hcfg.len_tmp]
  have hp1_fst : p1.map Prod.fst = cfg.nextRegs := mem_zip_fst hlen_nt
  have hp1_snd : p1.map Prod.snd = cfg.tmpRegs := mem_zip_snd hlen_nt
  have hp1 := movePairs_disjoint_apply p1
    (by rw [hp1_fst]; exact hcfg.next_nd)
    (by rw [hp1_snd]; exact hcfg.tmp_nd)
    (by
      intro a ha b hb heq
      have ha1 : a.1 ∈ cfg.nextRegs := by rw [← hp1_fst]; exact List.mem_map.mpr ⟨a, ha, rfl⟩
      have hb2 : b.2 ∈ cfg.tmpRegs := by rw [← hp1_snd]; exact List.mem_map.mpr ⟨b, hb, rfl⟩
      exact hcfg.tmp_disj_next b.2 hb2 (heq ▸ ha1))
    s2
  have hp3s_fst : p3s.map Prod.fst = cfg.tmpRegs := mem_zip_fst hcfg.len_tmp
  have hp3s_snd : p3s.map Prod.snd = cfg.stateRegs := mem_zip_snd hcfg.len_tmp
  have hp3s := movePairs_disjoint_apply p3s
    (by rw [hp3s_fst]; exact hcfg.tmp_nd)
    (by rw [hp3s_snd]; exact hcfg.state_nd)
    (by
      intro a ha b hb heq
      have ha1 : a.1 ∈ cfg.tmpRegs := by rw [← hp3s_fst]; exact List.mem_map.mpr ⟨a, ha, rfl⟩
      have hb2 : b.2 ∈ cfg.stateRegs := by rw [← hp3s_snd]; exact List.mem_map.mpr ⟨b, hb, rfl⟩
      exact hcfg.tmp_disj_state a.1 ha1 (heq ▸ hb2))
    s4
  have hp3i_fst : p3i.map Prod.fst = cfg.bakRegs := mem_zip_fst hcfg.len_bak
  have hp3i_snd : p3i.map Prod.snd = cfg.invRegs := mem_zip_snd hcfg.len_bak
  have hp3i := movePairs_disjoint_apply p3i
    (by rw [hp3i_fst]; exact hcfg.bak_nd)
    (by rw [hp3i_snd]; exact hcfg.inv_nd)
    (by
      intro a ha b hb heq
      have ha1 : a.1 ∈ cfg.bakRegs := by rw [← hp3i_fst]; exact List.mem_map.mpr ⟨a, ha, rfl⟩
      have hb2 : b.2 ∈ cfg.invRegs := by rw [← hp3i_snd]; exact List.mem_map.mpr ⟨b, hb, rfl⟩
      exact hcfg.bak_disj_inv a.1 ha1 (heq ▸ hb2))
    s5
  refine ⟨?_, ?_, ?_⟩
  · -- State registers hold `absStep abs i`
    intro i hi
    have hi_tmp : i < cfg.tmpRegs.length := by rw [hcfg.len_tmp]; exact hi
    have hi_next : i < cfg.nextRegs.length := by rw [hcfg.len_next]; exact hi
    let st_i := cfg.stateRegs[i]'hi
    let tmp_i := cfg.tmpRegs[i]'hi_tmp
    let nxt_i := cfg.nextRegs[i]'hi_next
    have hst_mem : st_i ∈ cfg.stateRegs := List.getElem_mem hi
    have htmp_mem : tmp_i ∈ cfg.tmpRegs := List.getElem_mem hi_tmp
    have hst_not_bak : st_i ∉ p3i.map Prod.fst := by
      rw [hp3i_fst]; intro h; exact hcfg.bak_disj_state st_i h hst_mem
    have hst_not_inv : st_i ∉ p3i.map Prod.snd := by
      rw [hp3i_snd]; exact hcfg.state_disj_inv st_i hst_mem
    rw [hp3i.2.2 st_i hst_not_bak hst_not_inv]
    have hmem_p3s : (tmp_i, st_i) ∈ p3s := getElem_mem_zip i hi_tmp hi
    have hs5_st : s5 st_i = s4 st_i + s4 tmp_i := hp3s.2.1 (tmp_i, st_i) hmem_p3s
    have hs4_st : s4 st_i = 0 := drainList_mem (hcfg.state_sub_drain st_i hst_mem) s3
    have hs4_tmp : s4 tmp_i = s3 tmp_i := drainList_not_mem (hcfg.tmp_disj_drain tmp_i htmp_mem) s3
    have hmem_p1 : (nxt_i, tmp_i) ∈ p1 := getElem_mem_zip i hi_next hi_tmp
    have hs3_tmp : s3 tmp_i = s2 tmp_i + s2 nxt_i := hp1.2.1 (nxt_i, tmp_i) hmem_p1
    have hs2_tmp : s2 tmp_i = 0 := hspec.2.2.1 tmp_i htmp_mem
    have hs2_nxt : s2 nxt_i = absStep abs i := hspec.1 i hi_next
    omega
  · -- Invariant registers hold `inv j`
    intro j hj
    have hj_bak : j < cfg.bakRegs.length := by rw [hcfg.len_bak]; exact hj
    let inv_j := cfg.invRegs[j]'hj
    let bak_j := cfg.bakRegs[j]'hj_bak
    have hinv_mem : inv_j ∈ cfg.invRegs := List.getElem_mem hj
    have hbak_mem : bak_j ∈ cfg.bakRegs := List.getElem_mem hj_bak
    have hmem_p3i : (bak_j, inv_j) ∈ p3i := getElem_mem_zip j hj_bak hj
    rw [hp3i.2.1 (bak_j, inv_j) hmem_p3i]
    have hinv_not_tmp : inv_j ∉ p3s.map Prod.fst := by
      rw [hp3s_fst]; intro h; exact hcfg.tmp_disj_inv inv_j h hinv_mem
    have hinv_not_st : inv_j ∉ p3s.map Prod.snd := by
      rw [hp3s_snd]; intro h; exact hcfg.state_disj_inv inv_j h hinv_mem
    have hbak_not_tmp : bak_j ∉ p3s.map Prod.fst := by
      rw [hp3s_fst]; intro h; exact hcfg.tmp_disj_bak bak_j h hbak_mem
    have hbak_not_st : bak_j ∉ p3s.map Prod.snd := by
      rw [hp3s_snd]; exact hcfg.bak_disj_state bak_j hbak_mem
    have hs5_inv : s5 inv_j = s4 inv_j := hp3s.2.2 inv_j hinv_not_tmp hinv_not_st
    have hs5_bak : s5 bak_j = s4 bak_j := hp3s.2.2 bak_j hbak_not_tmp hbak_not_st
    have hs4_inv : s4 inv_j = s3 inv_j := drainList_not_mem (hcfg.inv_disj_drain inv_j hinv_mem) s3
    have hs4_bak : s4 bak_j = s3 bak_j := drainList_not_mem (hcfg.bak_disj_drain bak_j hbak_mem) s3
    have hs3_inv : s3 inv_j = 0 := by
      by_cases hmem_n : inv_j ∈ p1.map Prod.fst
      · rcases List.mem_map.mp hmem_n with ⟨q, hq, hq1⟩
        rw [← hq1]; exact hp1.1 q hq
      · have hnot_t : inv_j ∉ p1.map Prod.snd := by
          rw [hp1_snd]; intro h; exact hcfg.tmp_disj_inv inv_j h hinv_mem
        have h := hp1.2.2 inv_j hmem_n hnot_t
        exact h.trans (hspec.2.2.2.1 inv_j hinv_mem)
    have hs3_bak : s3 bak_j = inv j := by
      have hnot_n : bak_j ∉ p1.map Prod.fst := by
        rw [hp1_fst]; exact hcfg.bak_disj_next bak_j hbak_mem
      have hnot_t : bak_j ∉ p1.map Prod.snd := by
        rw [hp1_snd]; intro h; exact hcfg.tmp_disj_bak bak_j h hbak_mem
      have h := hp1.2.2 bak_j hnot_n hnot_t
      exact h.trans (hspec.2.1 j hj_bak)
    dsimp only
    omega
  · -- Every non-state, non-invariant register is 0
    intro r hr_st hr_inv
    by_cases hr_bak : r ∈ cfg.bakRegs
    · have hmem_f : r ∈ p3i.map Prod.fst := by rw [hp3i_fst]; exact hr_bak
      rcases List.mem_map.mp hmem_f with ⟨q, hq, rfl⟩
      exact hp3i.1 q hq
    · have hr_not_f : r ∉ p3i.map Prod.fst := by rw [hp3i_fst]; exact hr_bak
      have hr_not_s : r ∉ p3i.map Prod.snd := by rw [hp3i_snd]; exact hr_inv
      rw [hp3i.2.2 r hr_not_f hr_not_s]
      by_cases hr_tmp : r ∈ cfg.tmpRegs
      · have hmem_f : r ∈ p3s.map Prod.fst := by rw [hp3s_fst]; exact hr_tmp
        rcases List.mem_map.mp hmem_f with ⟨q, hq, rfl⟩
        exact hp3s.1 q hq
      · have hr_not_t : r ∉ p3s.map Prod.fst := by rw [hp3s_fst]; exact hr_tmp
        have hr_not_st' : r ∉ p3s.map Prod.snd := by rw [hp3s_snd]; exact hr_st
        have hs5_r : s5 r = s4 r := hp3s.2.2 r hr_not_t hr_not_st'
        rw [hs5_r]
        by_cases hr_dr : r ∈ cfg.drainRegs
        · exact drainList_mem hr_dr s3
        · have hs4_r : s4 r = s3 r := drainList_not_mem hr_dr s3
          rw [hs4_r]
          by_cases hr_nxt : r ∈ cfg.nextRegs
          · have hmem_f : r ∈ p1.map Prod.fst := by rw [hp1_fst]; exact hr_nxt
            rcases List.mem_map.mp hmem_f with ⟨q, hq, rfl⟩
            exact hp1.1 q hq
          · have hr_not_n : r ∉ p1.map Prod.fst := by rw [hp1_fst]; exact hr_nxt
            have hr_not_t' : r ∉ p1.map Prod.snd := by rw [hp1_snd]; exact hr_tmp
            have hs3_r : s3 r = s2 r := hp1.2.2 r hr_not_n hr_not_t'
            exact hs3_r.trans (hspec.2.2.2.2 r hr_dr hr_tmp hr_bak hr_inv hr_nxt)

/-- **Theorem 2 (`fused_iter_sim`)**: Iterating `fusedStep` `n` times simulates `n` abstract steps. -/
theorem fused_iter_sim (cfg : LoopFuseCfg) (hcfg : ValidCfg cfg)
    (inv : Nat → Nat) (body : RegState → RegState) (absStep : (Nat → Nat) → (Nat → Nat))
    (hbody : BodySpec cfg inv body absStep) :
    ∀ (n : Nat) (s : RegState) (abs : Nat → Nat),
      Sim cfg inv s abs →
      Sim cfg inv (iterFn n (fusedStep cfg body) s) (iterFn n absStep abs)
  | 0, _, _, hsim => hsim
  | n + 1, s, abs, hsim =>
      fused_iter_sim cfg hcfg inv body absStep hbody n
        (fusedStep cfg body s) (absStep abs)
        (fused_single_pass_sim cfg hcfg inv body absStep hbody s abs hsim)

/-- **Theorem 3 (`fused_bounded_guard_sim`)**: Bounded guarded `for (limit) while (guard > 0)`
    simulation when the guard reads state register `g < cfg.stateRegs.length`. -/
theorem fused_bounded_guard_sim (cfg : LoopFuseCfg) (hcfg : ValidCfg cfg)
    (inv : Nat → Nat) (body : RegState → RegState) (absStep : (Nat → Nat) → (Nat → Nat))
    (hbody : BodySpec cfg inv body absStep)
    (g : Nat) (hg : g < cfg.stateRegs.length) :
    ∀ (limit : Nat) (s : RegState) (abs : Nat → Nat),
      Sim cfg inv s abs →
      Sim cfg inv
        (guardedIterFn limit (fun st => st (cfg.stateRegs[g]'hg)) (fusedStep cfg body) s)
        (guardedIterFn limit (fun a => a g) absStep abs)
  | 0, _, _, hsim => hsim
  | limit + 1, s, abs, hsim => by
      have hguard : s (cfg.stateRegs[g]'hg) = abs g := hsim.1 g hg
      simp only [guardedIterFn, hguard]
      by_cases h0 : abs g = 0
      · simp only [h0, ↓reduceIte]; exact hsim
      · simp only [h0, ↓reduceIte]
        exact fused_bounded_guard_sim cfg hcfg inv body absStep hbody g hg limit
          (fusedStep cfg body s) (absStep abs)
          (fused_single_pass_sim cfg hcfg inv body absStep hbody s abs hsim)

/-- **Theorem 4 (`fused_firstZeroAt_iff`)**: Exact halting-step equivalence (`firstZeroAt`)
    between the fused TIPL state machine and the abstract loop for unbounded `while`. -/
theorem fused_firstZeroAt_iff (cfg : LoopFuseCfg) (hcfg : ValidCfg cfg)
    (inv : Nat → Nat) (body : RegState → RegState) (absStep : (Nat → Nat) → (Nat → Nat))
    (hbody : BodySpec cfg inv body absStep)
    (g : Nat) (hg : g < cfg.stateRegs.length)
    (s : RegState) (abs : Nat → Nat) (hsim : Sim cfg inv s abs) (k : Nat) :
    firstZeroAt (fun st => st (cfg.stateRegs[g]'hg)) (fusedStep cfg body) s k ↔
      firstZeroAt (fun a => a g) absStep abs k := by
  have hstep_eq : ∀ j : Nat,
      (iterFn j (fusedStep cfg body) s) (cfg.stateRegs[g]'hg) = (iterFn j absStep abs) g :=
    fun j => (fused_iter_sim cfg hcfg inv body absStep hbody j s abs hsim).1 g hg
  dsimp only [firstZeroAt]
  constructor
  · rintro ⟨hpos, hzero⟩
    exact ⟨fun j hj => by rw [← hstep_eq j]; exact hpos j hj, by rw [← hstep_eq k]; exact hzero⟩
  · rintro ⟨hpos, hzero⟩
    exact ⟨fun j hj => by rw [hstep_eq j]; exact hpos j hj, by rw [hstep_eq k]; exact hzero⟩

/-- **Theorem 5 (`fused_never_zero_iff`)**: Exact non-termination equivalence (`neverZero`)
    between the fused TIPL state machine and the abstract loop for unbounded `while`. -/
theorem fused_never_zero_iff (cfg : LoopFuseCfg) (hcfg : ValidCfg cfg)
    (inv : Nat → Nat) (body : RegState → RegState) (absStep : (Nat → Nat) → (Nat → Nat))
    (hbody : BodySpec cfg inv body absStep)
    (g : Nat) (hg : g < cfg.stateRegs.length)
    (s : RegState) (abs : Nat → Nat) (hsim : Sim cfg inv s abs) :
    neverZero (fun st => st (cfg.stateRegs[g]'hg)) (fusedStep cfg body) s ↔
      neverZero (fun a => a g) absStep abs := by
  have hstep_eq : ∀ j : Nat,
      (iterFn j (fusedStep cfg body) s) (cfg.stateRegs[g]'hg) = (iterFn j absStep abs) g :=
    fun j => (fused_iter_sim cfg hcfg inv body absStep hbody j s abs hsim).1 g hg
  dsimp only [neverZero]
  constructor
  · intro h k; rw [← hstep_eq k]; exact h k
  · intro h k; rw [hstep_eq k]; exact h k

/-! ## Phase-2 Drain Elision & Acyclic Temp-Register Elision -/

/-- Single zero-register elision from a drain list. -/
theorem drainList_elide_zero (rs₁ rs₂ : List Nat) (r : Nat) (s : RegState) (h0 : s r = 0) :
    drainList (rs₁ ++ r :: rs₂) s = drainList (rs₁ ++ rs₂) s := by
  induction rs₁ generalizing s with
  | nil =>
    simp only [List.nil_append, drainList]
    rw [drainReg_zero_eq h0]
  | cons a as ih =>
    simp only [List.cons_append, drainList]
    have h0' : drainReg a s r = 0 := by
      by_cases hra : r = a
      · subst hra; exact drainReg_self r s
      · rw [drainReg_ne hra]; exact h0
    exact ih (drainReg a s) h0'

/-- **Theorem 6 (`drain_elision_sound`)**: Filtering out any registers that are already zero in `s`
    from a Phase-2 drain list produces the exact same register state. -/
theorem drain_elision_sound (rs : List Nat) (skip : Nat → Bool) (s : RegState)
    (hskip : ∀ r, skip r = true → s r = 0) :
    drainList (rs.filter (fun r => !skip r)) s = drainList rs s := by
  induction rs generalizing s with
  | nil => rfl
  | cons a as ih =>
    simp only [List.filter_cons, drainList]
    cases hs : skip a with
    | true =>
      simp only [Bool.not_true]
      rw [drainReg_zero_eq (hskip a hs)]
      exact ih s hskip
    | false =>
      simp only [Bool.not_false]
      apply ih (drainReg a s)
      intro r hr
      by_cases hra : r = a
      · subst hra; exact drainReg_self r s
      · rw [drainReg_ne hra]; exact hskip r hr

/-- Acyclicity predicate for a sequential `(src, dst)` move schedule:
    each `src` is distinct from its `dst`, no later `src` equals an earlier `dst`,
    all `src`s are distinct, and all `dst`s are distinct. -/
def AcyclicMoves : List (Nat × Nat) → Prop
  | [] => True
  | (src, dst) :: ps =>
      src ≠ dst ∧
      src ∉ ps.map Prod.fst ∧
      dst ∉ ps.map Prod.snd ∧
      dst ∉ ps.map Prod.fst ∧
      AcyclicMoves ps

private theorem movePairs_acyclic_eval :
    ∀ (ps : List (Nat × Nat)) (s : RegState),
      AcyclicMoves ps →
      (∀ d, d ∈ ps.map Prod.snd → d ∉ ps.map Prod.fst → s d = 0) →
      (∀ p, p ∈ ps → movePairs ps s p.2 = s p.1) ∧
      (∀ r, r ∈ ps.map Prod.fst → r ∉ ps.map Prod.snd → movePairs ps s r = 0) ∧
      (∀ r, r ∉ ps.map Prod.fst → r ∉ ps.map Prod.snd → movePairs ps s r = s r)
  | [], _, _, _ => ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ _ _ => rfl)⟩
  | (src, dst) :: ps, s, ⟨hsd, hsrc_nd, hdst_nd, hdst_not_later_src, hacyc⟩, hzero => by
      have hzero' : ∀ d, d ∈ ps.map Prod.snd → d ∉ ps.map Prod.fst → moveReg src dst s d = 0 := by
        intro d hd_in hd_not_src
        have hd_ne_dst : d ≠ dst := fun h => hdst_nd (h ▸ hd_in)
        by_cases hd_eq_src : d = src
        · subst hd_eq_src; exact moveReg_src hsd s
        · rw [moveReg_other hd_eq_src hd_ne_dst]
          exact hzero d (by simp [hd_in]) (by simp [hd_eq_src, hd_not_src])
      have ih := movePairs_acyclic_eval ps (moveReg src dst s) hacyc hzero'
      simp only [movePairs]
      refine ⟨?_, ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | htail
        · rw [ih.2.2 dst hdst_not_later_src hdst_nd, moveReg_dst hsd]
          have hsd0 : s dst = 0 := hzero dst (by simp) (by simp [hsd.symm, hdst_not_later_src])
          dsimp only
          omega
        · rw [ih.1 q htail]
          have hq1_ne_src : q.1 ≠ src := fun h => hsrc_nd (List.mem_map.mpr ⟨q, htail, h⟩)
          have hq1_ne_dst : q.1 ≠ dst := fun h => hdst_not_later_src (List.mem_map.mpr ⟨q, htail, h⟩)
          exact moveReg_other hq1_ne_src hq1_ne_dst s
      · intro r hr_in hr_not_dst
        simp only [List.map_cons, List.mem_cons] at hr_in hr_not_dst
        have hr_ne_dst : r ≠ dst := fun h => hr_not_dst (Or.inl h)
        have hr_not_dst' : r ∉ ps.map Prod.snd := fun h => hr_not_dst (Or.inr h)
        rcases hr_in with rfl | hr_tail
        · rw [ih.2.2 r hsrc_nd hr_not_dst', moveReg_src hsd]
        · exact ih.2.1 r hr_tail hr_not_dst'
      · intro r hr_not_src hr_not_dst
        simp only [List.map_cons, List.mem_cons] at hr_not_src hr_not_dst
        have hr_ne_src : r ≠ src := fun h => hr_not_src (Or.inl h)
        have hr_ne_dst : r ≠ dst := fun h => hr_not_dst (Or.inl h)
        have hr_not_src' : r ∉ ps.map Prod.fst := fun h => hr_not_src (Or.inr h)
        have hr_not_dst' : r ∉ ps.map Prod.snd := fun h => hr_not_dst (Or.inr h)
        rw [ih.2.2 r hr_not_src' hr_not_dst', moveReg_other hr_ne_src hr_ne_dst]

private theorem acyclic_nodup_fst {ps : List (Nat × Nat)} (h : AcyclicMoves ps) :
    (ps.map Prod.fst).Nodup := by
  induction ps with
  | nil => exact List.nodup_nil
  | cons p ps ih =>
    cases p with
    | mk src dst =>
      exact List.nodup_cons.mpr ⟨h.2.1, ih h.2.2.2.2⟩

private theorem acyclic_nodup_snd {ps : List (Nat × Nat)} (h : AcyclicMoves ps) :
    (ps.map Prod.snd).Nodup := by
  induction ps with
  | nil => exact List.nodup_nil
  | cons p ps ih =>
    cases p with
    | mk src dst =>
      exact List.nodup_cons.mpr ⟨h.2.2.1, ih h.2.2.2.2⟩

/-- **Theorem 7 (`acyclic_tmp_elision_sound`)**: For any acyclic move schedule `ps`, direct
    in-place execution `movePairs ps s` produces the exact same register state as routing every
    move through fresh zero temporary registers `tmps` (Phase 1 `src → tmp`, Phase 3 `tmp → dst`). -/
theorem acyclic_tmp_elision_sound (ps : List (Nat × Nat)) (tmps : List Nat) (s : RegState)
    (hacyc : AcyclicMoves ps)
    (hlen : tmps.length = ps.length)
    (htmp_nd : tmps.Nodup)
    (htmp_disj_src : ∀ t, t ∈ tmps → t ∉ ps.map Prod.fst)
    (htmp_disj_dst : ∀ t, t ∈ tmps → t ∉ ps.map Prod.snd)
    (htmp_zero : ∀ t, t ∈ tmps → s t = 0)
    (hdst_zero : ∀ d, d ∈ ps.map Prod.snd → d ∉ ps.map Prod.fst → s d = 0) :
    movePairs ps s =
      movePairs (tmps.zip (ps.map Prod.snd)) (movePairs ((ps.map Prod.fst).zip tmps) s) := by
  let srcs := ps.map Prod.fst
  let dsts := ps.map Prod.snd
  let p1 := srcs.zip tmps
  let p2 := tmps.zip dsts
  have hlen_s : srcs.length = tmps.length := by simp [srcs, hlen]
  have hlen_d : tmps.length = dsts.length := by simp [dsts, hlen]
  have hp1_fst : p1.map Prod.fst = srcs := mem_zip_fst hlen_s
  have hp1_snd : p1.map Prod.snd = tmps := mem_zip_snd hlen_s
  have hp2_fst : p2.map Prod.fst = tmps := mem_zip_fst hlen_d
  have hp2_snd : p2.map Prod.snd = dsts := mem_zip_snd hlen_d
  have hp1 := movePairs_disjoint_apply p1
    (by rw [hp1_fst]; exact acyclic_nodup_fst hacyc)
    (by rw [hp1_snd]; exact htmp_nd)
    (by
      intro a ha b hb heq
      have ha1 : a.1 ∈ srcs := by rw [← hp1_fst]; exact List.mem_map.mpr ⟨a, ha, rfl⟩
      have hb2 : b.2 ∈ tmps := by rw [← hp1_snd]; exact List.mem_map.mpr ⟨b, hb, rfl⟩
      exact htmp_disj_src b.2 hb2 (heq ▸ ha1))
    s
  let s1 := movePairs p1 s
  have hp2 := movePairs_disjoint_apply p2
    (by rw [hp2_fst]; exact htmp_nd)
    (by rw [hp2_snd]; exact acyclic_nodup_snd hacyc)
    (by
      intro a ha b hb heq
      have ha1 : a.1 ∈ tmps := by rw [← hp2_fst]; exact List.mem_map.mpr ⟨a, ha, rfl⟩
      have hb2 : b.2 ∈ dsts := by rw [← hp2_snd]; exact List.mem_map.mpr ⟨b, hb, rfl⟩
      exact htmp_disj_dst a.1 ha1 (heq ▸ hb2))
    s1
  have hdir := movePairs_acyclic_eval ps s hacyc hdst_zero
  funext r
  by_cases hr_dst : r ∈ dsts
  · rcases List.mem_iff_getElem.mp hr_dst with ⟨i, hi_d, rfl⟩
    have hi_p : i < ps.length := by simpa [dsts] using hi_d
    have hi_t : i < tmps.length := by rw [hlen]; exact hi_p
    have hi_s : i < srcs.length := by simpa [srcs] using hi_p
    have hmem_p : ps[i]'hi_p ∈ ps := List.getElem_mem hi_p
    have hL : movePairs ps s (dsts[i]'hi_d) = s (srcs[i]'hi_s) := by
      have := hdir.1 (ps[i]'hi_p) hmem_p
      simpa [srcs, dsts] using this
    have hmem_p2 : (tmps[i]'hi_t, dsts[i]'hi_d) ∈ p2 := getElem_mem_zip i hi_t hi_d
    have hmem_p1 : (srcs[i]'hi_s, tmps[i]'hi_t) ∈ p1 := getElem_mem_zip i hi_s hi_t
    have hR1 : movePairs p2 s1 (dsts[i]'hi_d) = s1 (dsts[i]'hi_d) + s1 (tmps[i]'hi_t) :=
      hp2.2.1 _ hmem_p2
    have hs1_tmp : s1 (tmps[i]'hi_t) = s (tmps[i]'hi_t) + s (srcs[i]'hi_s) :=
      hp1.2.1 _ hmem_p1
    have htz : s (tmps[i]'hi_t) = 0 := htmp_zero _ (List.getElem_mem hi_t)
    have hs1_dst : s1 (dsts[i]'hi_d) = 0 := by
      by_cases hds : (dsts[i]'hi_d) ∈ srcs
      · have hmem_f : (dsts[i]'hi_d) ∈ p1.map Prod.fst := by rw [hp1_fst]; exact hds
        rcases List.mem_map.mp hmem_f with ⟨q, hq, hq1⟩
        rw [← hq1]; exact hp1.1 q hq
      · have hnot_t : (dsts[i]'hi_d) ∉ p1.map Prod.snd := by
          rw [hp1_snd]; intro h; exact htmp_disj_dst _ h (List.getElem_mem hi_d)
        have hnot_f : (dsts[i]'hi_d) ∉ p1.map Prod.fst := by rw [hp1_fst]; exact hds
        exact (hp1.2.2 _ hnot_f hnot_t).trans (hdst_zero _ (List.getElem_mem hi_d) hds)
    change movePairs ps s (dsts[i]'hi_d) = movePairs p2 s1 (dsts[i]'hi_d)
    rw [hL, hR1, hs1_dst, hs1_tmp, htz]
    omega
  · by_cases hr_tmp : r ∈ tmps
    · have hr_not_src : r ∉ srcs := htmp_disj_src r hr_tmp
      have hL : movePairs ps s r = s r := hdir.2.2 r hr_not_src hr_dst
      have htz : s r = 0 := htmp_zero r hr_tmp
      have hmem_f : r ∈ p2.map Prod.fst := by rw [hp2_fst]; exact hr_tmp
      rcases List.mem_map.mp hmem_f with ⟨q, hq, hq1⟩
      change movePairs ps s r = movePairs p2 s1 r
      rw [hL, htz, ← hq1, hp2.1 q hq]
    · have hr_not_p2f : r ∉ p2.map Prod.fst := by rw [hp2_fst]; exact hr_tmp
      have hr_not_p2s : r ∉ p2.map Prod.snd := by rw [hp2_snd]; exact hr_dst
      change movePairs ps s r = movePairs p2 s1 r
      rw [hp2.2.2 r hr_not_p2f hr_not_p2s]
      by_cases hr_src : r ∈ srcs
      · have hL : movePairs ps s r = 0 := hdir.2.1 r hr_src hr_dst
        have hmem_f : r ∈ p1.map Prod.fst := by rw [hp1_fst]; exact hr_src
        rcases List.mem_map.mp hmem_f with ⟨q, hq, hq1⟩
        have hs1_q : s1 r = 0 := by rw [← hq1]; exact hp1.1 q hq
        rw [hL, hs1_q]
      · have hL : movePairs ps s r = s r := hdir.2.2 r hr_src hr_dst
        have hr_not_p1f : r ∉ p1.map Prod.fst := by rw [hp1_fst]; exact hr_src
        have hr_not_p1s : r ∉ p1.map Prod.snd := by rw [hp1_snd]; exact hr_tmp
        have hs1_r : s1 r = s r := hp1.2.2 r hr_not_p1f hr_not_p1s
        rw [hL, hs1_r]

end Pimp.LoopFuse
