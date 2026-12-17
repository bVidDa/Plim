import Pimp.Eid
import Pimp.Semantics

/-!
# Pimp v0.3.0 Affine Census Reduction Soundness & `eid-v1` Progression Laws (`Pimp.Affine`)

Machine-checked zero-`sorry`, zero-custom-axiom proofs of:
1. Pure-β (no-η) soundness of the affine census reduction rules used in `Pimp v0.3.0`:
   - `beta_id_apply`: `I t →* t` for arbitrary `t : Term`.
   - `beta_ii_apply`: `(I I) t →* t` for arbitrary `t : Term`.
   - `beta_zero_apply_any`: `(num 0) t →* I` for arbitrary (even diverging) `t : Term`.
   - `beta_k_apply`: `K a b →* a` for arbitrary `a` and arbitrary (even diverging) `b : Term`.
   - `beta_lam_zero_apply`: `λ. ((num 0) t) →* λ. I` for arbitrary `t : Term`.
2. Exact `eid-v1` codec affine progression equations and matching decode inverses:
   - `I T`: `encodeHead 0 .app 0 false (encodeHead 1 (.var 0) 0 true q) = 36 * q + 1`.
   - `0 T`: `encodeHead 0 .app 0 false (encodeHead 0 (.nat 0) 0 true q) = 18 * q + 7`.
   - `λv0. (0 T)`: `encodeHead 1 .app 0 false (encodeHead 0 (.nat 0) 1 true q) = 72 * q + 33`.
-/

namespace Pimp.Affine

open Pimp.Gamma
open Pimp.Eid
open Pimp.Semantics
open Pimp.Semantics.Term

/-! ## Pure-β Soundness of Affine Census Reduction Rules -/

/-- Exact pure-β identity application: `I t →* t` for any `t : Term`. -/
theorem beta_id_apply (t : Term) : Steps (app I t) t := by
  exact Steps.single Beta.root

/-- Exact pure-β `(I I) t →* t` for any `t : Term`. -/
theorem beta_ii_apply (t : Term) : Steps (app (app I I) t) t := by
  refine ((beta_id_apply I).context (fun f => app f t) Beta.left).trans ?_
  exact beta_id_apply t

/-- Exact pure-β zero application: `(num 0) t →* I` for arbitrary (even diverging) `t : Term`. -/
theorem beta_zero_apply_any (t : Term) : Steps (app (num 0) t) I :=
  zero_apply_eq_id t

/-- Constant combinator `K = λx. λy. x` (De Bruijn `λ. λ. 1`). -/
def K : Term := lam (lam (var 1))

/-- Exact pure-β `K` application: `K a b →* a` for arbitrary `a` and arbitrary (even diverging) `b : Term`. -/
theorem beta_k_apply (a b : Term) : Steps (app (app K a) b) a := by
  have h1 : Beta (app (app K a) b) (app (lam (lift 0 a)) b) := by
    apply Beta.left
    exact Beta.root
  apply Steps.next h1
  apply Steps.next Beta.root
  rw [subst_lift]
  exact .refl

/-- Exact pure-β depth-1 zero application: `λv0. (0 T) →* λv0. λv1. v1` (`lam I`). -/
theorem beta_lam_zero_apply (t : Term) : Steps (lam (app (num 0) t)) (lam I) :=
  (beta_zero_apply_any t).context lam Beta.body

/-! ## `eid-v1` Codec Affine Progressions & Decode Inverses -/

private theorem encodeHead_left_I (q : Nat) :
    encodeHead 1 (.var 0) 0 true q = 12 * q := by
  simp [encodeHead, encodeHeadWith, encodePayload, wrapLams, GAMMA]
  omega

private theorem encodeHead_left_zero (q : Nat) :
    encodeHead 0 (.nat 0) 0 true q = 6 * q + 2 := by
  simp [encodeHead, encodeHeadWith, encodePayload, wrapLams, GAMMA, gammaEncode_zero]
  omega

private theorem encodeHead_depth1_left_zero (q : Nat) :
    encodeHead 0 (.nat 0) 1 true q = 8 * q + 3 := by
  simp [encodeHead, encodeHeadWith, encodePayload, wrapLams, GAMMA, gammaEncode_zero]
  omega

/-- Exact `eid-v1` root affine progression for `App(I, T)`: `36 * q + 1`. -/
theorem eid_app_left_I_affine (q : Nat) :
    encodeHead 0 .app 0 false (encodeHead 1 (.var 0) 0 true q) = 36 * q + 1 := by
  rw [encodeHead_left_I]
  simp [encodeHead, encodeHeadWith, encodePayload, wrapLams, GAMMA]
  omega

/-- Exact root header decode inverse for `36 * q + 1`. -/
theorem decodeHead_app_left_I_root (q : Nat) :
    decodeHead (36 * q + 1) 0 false = (0, .app, 12 * q) := by
  have henc : encodeHead 0 .app 0 false (12 * q) = 36 * q + 1 := by
    rw [← encodeHead_left_I q, eid_app_left_I_affine]
  rw [← henc]
  exact decodeHead_encodeHead 0 .app 0 false (12 * q) trivial

/-- Exact left-child header decode inverse for `12 * q` (at `d = 0, more = true`). -/
theorem decodeHead_app_left_I_child (q : Nat) :
    decodeHead (12 * q) 0 true = (1, .var 0, q) := by
  rw [← encodeHead_left_I q]
  exact decodeHead_encodeHead 1 (.var 0) 0 true q ⟨by omega, fun hf => Bool.noConfusion hf⟩

/-- Combined two-step `eid-v1` decode inverse for `36 * q + 1` (`App(I, T)` with remainder `q`). -/
theorem decode_app_left_I_affine (q : Nat) :
    let (k0, kind0, acc0) := decodeHead (36 * q + 1) 0 false
    (k0, kind0) = (0, .app) ∧ decodeHead acc0 0 true = (1, .var 0, q) := by
  rw [decodeHead_app_left_I_root]
  exact ⟨rfl, decodeHead_app_left_I_child q⟩

/-- Exact `eid-v1` root affine progression for `App(0, T)`: `18 * q + 7`. -/
theorem eid_app_left_zero_affine (q : Nat) :
    encodeHead 0 .app 0 false (encodeHead 0 (.nat 0) 0 true q) = 18 * q + 7 := by
  rw [encodeHead_left_zero]
  simp [encodeHead, encodeHeadWith, encodePayload, wrapLams, GAMMA]
  omega

/-- Exact root header decode inverse for `18 * q + 7`. -/
theorem decodeHead_app_left_zero_root (q : Nat) :
    decodeHead (18 * q + 7) 0 false = (0, .app, 6 * q + 2) := by
  have henc : encodeHead 0 .app 0 false (6 * q + 2) = 18 * q + 7 := by
    rw [← encodeHead_left_zero q, eid_app_left_zero_affine]
  rw [← henc]
  exact decodeHead_encodeHead 0 .app 0 false (6 * q + 2) trivial

/-- Exact left-child header decode inverse for `6 * q + 2` (at `d = 0, more = true`). -/
theorem decodeHead_app_left_zero_child (q : Nat) :
    decodeHead (6 * q + 2) 0 true = (0, .nat 0, q) := by
  rw [← encodeHead_left_zero q]
  exact decodeHead_encodeHead 0 (.nat 0) 0 true q (fun hf => Bool.noConfusion hf)

/-- Combined two-step `eid-v1` decode inverse for `18 * q + 7` (`App(0, T)` with remainder `q`). -/
theorem decode_app_left_zero_affine (q : Nat) :
    let (k0, kind0, acc0) := decodeHead (18 * q + 7) 0 false
    (k0, kind0) = (0, .app) ∧ decodeHead acc0 0 true = (0, .nat 0, q) := by
  rw [decodeHead_app_left_zero_root]
  exact ⟨rfl, decodeHead_app_left_zero_child q⟩

/-- Exact `eid-v1` root affine progression for `λv0. (0 T)`: `72 * q + 33`. -/
theorem eid_lam_app_left_zero_affine (q : Nat) :
    encodeHead 1 .app 0 false (encodeHead 0 (.nat 0) 1 true q) = 72 * q + 33 := by
  rw [encodeHead_depth1_left_zero]
  simp [encodeHead, encodeHeadWith, encodePayload, wrapLams, GAMMA]
  omega

/-- Exact root header decode inverse for `72 * q + 33`. -/
theorem decodeHead_lam_app_left_zero_root (q : Nat) :
    decodeHead (72 * q + 33) 0 false = (1, .app, 8 * q + 3) := by
  have henc : encodeHead 1 .app 0 false (8 * q + 3) = 72 * q + 33 := by
    rw [← encodeHead_depth1_left_zero q, eid_lam_app_left_zero_affine]
  rw [← henc]
  exact decodeHead_encodeHead 1 .app 0 false (8 * q + 3) trivial

/-- Exact depth-1 left-child header decode inverse for `8 * q + 3` (at `d = 1, more = true`). -/
theorem decodeHead_lam_app_left_zero_child (q : Nat) :
    decodeHead (8 * q + 3) 1 true = (0, .nat 0, q) := by
  rw [← encodeHead_depth1_left_zero q]
  exact decodeHead_encodeHead 0 (.nat 0) 1 true q (fun hf => Bool.noConfusion hf)

/-- Combined two-step `eid-v1` decode inverse for `72 * q + 33` (`λv0. (0 T)` with remainder `q`). -/
theorem decode_lam_app_left_zero_affine (q : Nat) :
    let (k0, kind0, acc0) := decodeHead (72 * q + 33) 0 false
    (k0, kind0) = (1, .app) ∧ decodeHead acc0 1 true = (0, .nat 0, q) := by
  rw [decodeHead_lam_app_left_zero_root]
  exact ⟨rfl, decodeHead_lam_app_left_zero_child q⟩

/-! ## v0.6.0 General Affine Prefix Laws, Packed-Lambda Guards, Redirects & Bucket Completeness -/

/-- Exact affine stride contributed by `wrapLams steps d more`. -/
def wrapStride : Nat → Nat → Bool → Nat
  | 0, _, _ => 1
  | steps + 1, d, more =>
      (if more then d + 3 else 3) * wrapStride steps (d + 1) more

private theorem wrapStride_pos : ∀ (steps d : Nat) (more : Bool), 0 < wrapStride steps d more
  | 0, _, _ => by simp [wrapStride]
  | steps + 1, d, more => by
      unfold wrapStride
      have ih := wrapStride_pos steps (d + 1) more
      cases more <;> simp only [↓reduceIte, Bool.false_eq_true] <;> exact Nat.mul_pos (by omega) ih

private theorem wrapLams_affine :
    ∀ (steps d : Nat) (more : Bool) (acc : Nat),
      wrapLams steps d more acc = wrapLams steps d more 0 + wrapStride steps d more * acc
  | 0, _, _, acc => by simp [wrapLams, wrapStride]
  | steps + 1, d, more, acc => by
      simp only [wrapLams, wrapStride]
      rw [wrapLams_affine steps (d + 1) more acc]
      cases more with
      | true =>
        simp only [↓reduceIte]
        rw [Nat.mul_add, Nat.mul_assoc]
        omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Nat.mul_add, Nat.mul_assoc]
        omega

/-- Exact affine stride of `encodePayload kind D packed more`. -/
def payloadStride (kind : HeadKind) (D : Nat) (packed more : Bool) : Nat :=
  if more then
    let base := if packed then D + 2 else D + 3
    match kind with
    | .var _ => base
    | .app   => base
    | .nat c => base * 2 ^ (2 * ilog2 (c + 1) + 1)
  else
    match kind with
    | .var _ => 0
    | .app   => if packed then 2 else 3
    | .nat _ => 0

private theorem payloadStride_pos (kind : HeadKind) (D : Nat) (packed more : Bool)
    (h : more = true ∨ kind = .app) :
    0 < payloadStride kind D packed more := by
  unfold payloadStride
  cases more with
  | true =>
    simp only [↓reduceIte]
    cases kind with
    | var _ => cases packed <;> simp <;> omega
    | app   => cases packed <;> simp <;> omega
    | nat c =>
      have hpow : 0 < 2 ^ (2 * ilog2 (c + 1) + 1) := Nat.pow_pos (by omega)
      cases packed <;> simp only [↓reduceIte, Bool.false_eq_true] <;> exact Nat.mul_pos (by omega) hpow
  | false =>
    rcases h with hf | rfl
    · cases hf
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases packed <;> simp

private theorem encodePayload_affine (kind : HeadKind) (D : Nat) (packed more : Bool) (acc : Nat) :
    encodePayload kind D packed more acc =
      encodePayload kind D packed more 0 + payloadStride kind D packed more * acc := by
  unfold encodePayload payloadStride
  cases more with
  | true =>
    simp only [↓reduceIte]
    cases kind with
    | var v =>
      simp only [Nat.mul_zero, Nat.zero_add]
      omega
    | app =>
      simp only [Nat.mul_zero, Nat.zero_add]
      omega
    | nat c =>
      dsimp only
      rw [gammaEncode_affine c acc, Nat.mul_add, Nat.mul_assoc]
      omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases kind with
    | var v => simp
    | app =>
      cases packed <;> simp <;> omega
    | nat c => simp

/-- Exact affine stride of `encodeHead k kind d more`. -/
def headStride (k : Nat) (kind : HeadKind) (d : Nat) (more : Bool) : Nat :=
  let D := d + k
  let packed := decide (GAMMA ≤ k)
  let pStride := payloadStride kind D packed more
  let gStride := if packed then 2 ^ (2 * ilog2 (k - GAMMA + 1) + 1) * pStride else pStride
  wrapStride (min k GAMMA) d more * gStride

/-- **Theorem 1 (`encodeHead_affine`)**: Every `eid-v1` header encoder `encodeHead k kind d more`
    is exactly affine in its continuation `acc` (with strictly positive stride whenever
    `more = true ∨ kind = .app`). -/
theorem encodeHead_affine (k : Nat) (kind : HeadKind) (d : Nat) (more : Bool) (acc : Nat) :
    encodeHead k kind d more acc =
      encodeHead k kind d more 0 + headStride k kind d more * acc := by
  unfold encodeHead encodeHeadWith headStride
  dsimp only
  cases decide (GAMMA ≤ k) with
  | true =>
    simp only [↓reduceIte]
    rw [wrapLams_affine (min k GAMMA) d more (gammaEncode (k - GAMMA) (encodePayload kind (d + k) true more acc))]
    rw [wrapLams_affine (min k GAMMA) d more (gammaEncode (k - GAMMA) (encodePayload kind (d + k) true more 0))]
    rw [encodePayload_affine kind (d + k) true more acc]
    rw [gammaEncode_affine (k - GAMMA)
      (encodePayload kind (d + k) true more 0 + payloadStride kind (d + k) true more * acc)]
    rw [gammaEncode_affine (k - GAMMA) (encodePayload kind (d + k) true more 0)]
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc]
    omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [wrapLams_affine (min k GAMMA) d more (encodePayload kind (d + k) false more acc)]
    rw [wrapLams_affine (min k GAMMA) d more (encodePayload kind (d + k) false more 0)]
    rw [encodePayload_affine kind (d + k) false more acc]
    rw [Nat.mul_add, Nat.mul_assoc]
    omega

/-- Compose a prefix of `eid-v1` node headers `(k, kind, d, more)` around a hole remainder `acc`. -/
def encodePrefix : List (Nat × HeadKind × Nat × Bool) → Nat → Nat
  | [], acc => acc
  | (k, kind, d, more) :: rest, acc => encodeHead k kind d more (encodePrefix rest acc)

/-- Exact affine stride of a composed header prefix. -/
def prefixStride : List (Nat × HeadKind × Nat × Bool) → Nat
  | [] => 1
  | (k, kind, d, more) :: rest => headStride k kind d more * prefixStride rest

/-- **Theorem 2 (`encodePrefix_affine`)**: Any composed prefix of `eid-v1` node headers is
    exactly affine in the hole remainder `acc`: `encodePrefix pref acc = encodePrefix pref 0 + prefixStride pref * acc`. -/
theorem encodePrefix_affine :
    ∀ (pref : List (Nat × HeadKind × Nat × Bool)) (acc : Nat),
      encodePrefix pref acc = encodePrefix pref 0 + prefixStride pref * acc
  | [], acc => by simp [encodePrefix, prefixStride]
  | (k, kind, d, more) :: rest, acc => by
      simp only [encodePrefix, prefixStride]
      rw [encodePrefix_affine rest acc]
      rw [encodeHead_affine k kind d more (encodePrefix rest 0 + prefixStride rest * acc)]
      rw [encodeHead_affine k kind d more (encodePrefix rest 0)]
      rw [Nat.mul_add, Nat.mul_assoc]
      omega

/-- **Theorem 3 (`affine_from_two_points`)**: Any affine function `f q = a + b * q` is uniquely
    determined by its two-point probe `(f 0, f 1)` (justifying `affine.rs::TableBuilder::add_hole`). -/
theorem affine_from_two_points (f : Nat → Nat) (a b : Nat) (h : ∀ q, f q = a + b * q) :
    a = f 0 ∧ b = f 1 - f 0 ∧ (∀ q, f q = f 0 + (f 1 - f 0) * q) := by
  have h0 : f 0 = a := by simpa using h 0
  have h1 : f 1 = a + b := by simpa using h 1
  have hb : b = f 1 - f 0 := by omega
  refine ⟨h0.symm, hb, fun q => ?_⟩
  rw [h q, ← hb, h0]

/-- **Theorem 4 (`wrapLams_false_closed_form`)**: Exact subtraction-free closed form for terminal
    prefix λ-wrapping:
    `4 * wrapLams s d false acc + 3 * 3 ^ s + 2 * d = 4 * 3 ^ s * acc + 2 * (d + s) * 3 ^ s + 3`. -/
theorem wrapLams_false_closed_form :
    ∀ (s d acc : Nat),
      4 * wrapLams s d false acc + 3 * 3 ^ s + 2 * d =
        4 * 3 ^ s * acc + 2 * (d + s) * 3 ^ s + 3
  | 0, d, acc => by
      simp [wrapLams]
      omega
  | s + 1, d, acc => by
      simp only [wrapLams, Bool.false_eq_true, ↓reduceIte]
      have ih := wrapLams_false_closed_form s (d + 1) acc
      have hpow : 3 ^ (s + 1) = 3 * 3 ^ s := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      have h1 : 4 * (3 * wrapLams s (d + 1) false acc + d) =
          3 * (4 * wrapLams s (d + 1) false acc) + 4 * d := by omega
      have h2 : 4 * (3 * 3 ^ s) * acc = 3 * (4 * 3 ^ s * acc) := by
        calc
          4 * (3 * 3 ^ s) * acc = 4 * (3 * (3 ^ s * acc)) := by rw [Nat.mul_assoc, Nat.mul_assoc]
          _ = 3 * (4 * (3 ^ s * acc)) := by rw [Nat.mul_left_comm]
          _ = 3 * (4 * 3 ^ s * acc) := by rw [Nat.mul_assoc]
      have h3 : 2 * (d + (s + 1)) * (3 * 3 ^ s) = 3 * (2 * (d + 1 + s) * 3 ^ s) := by
        have hd : d + (s + 1) = d + 1 + s := by omega
        rw [hd, Nat.mul_left_comm (2 * (d + 1 + s)) 3 (3 ^ s), Nat.mul_assoc]
      rw [h1, h2, h3]
      omega

private theorem wrapLams_7_1_false (inner : Nat) :
    wrapLams 7 1 false inner = 2187 * inner + 7108 := by
  have h := wrapLams_false_closed_form 7 1 inner
  have hp : 3 ^ 7 = 2187 := by decide
  rw [hp] at h
  omega

private theorem wrapLams_6_2_false (inner : Nat) :
    wrapLams 6 2 false inner = 729 * inner + 2369 := by
  have h := wrapLams_false_closed_form 6 2 inner
  have hp : 3 ^ 6 = 729 := by decide
  rw [hp] at h
  omega

private theorem decodeHead_ge7_iff_exists_wrap7 (q : Nat) :
    7 ≤ (decodeHead q 1 false).1 ↔ ∃ inner : Nat, q = wrapLams 7 1 false inner := by
  constructor
  · intro hk
    have hinv := encodeHead_decodeHead q 1 false
    cases hd : decodeHead q 1 false with
    | mk k rest =>
      cases rest with
      | mk kind acc =>
        rw [hd] at hk hinv
        dsimp only at hk hinv
        unfold encodeHead encodeHeadWith at hinv
        dsimp only at hinv
        have hmin : 7 ≤ min k GAMMA := by unfold GAMMA; omega
        have hsplit : min k GAMMA = 7 + (min k GAMMA - 7) := by omega
        have hwrap_add : ∀ (a b d acc : Nat),
            wrapLams (a + b) d false acc = wrapLams a d false (wrapLams b (d + a) false acc) := by
          intro a
          induction a with
          | zero => intro b d acc; simp [wrapLams]
          | succ a ih =>
            intro b d acc
            have hstep : a + 1 + b = (a + b) + 1 := by omega
            rw [hstep, wrapLams, wrapLams, ih b (d + 1) acc]
            have hd' : d + 1 + a = d + (a + 1) := by omega
            rw [hd']
        rw [hsplit, hwrap_add] at hinv
        exact ⟨_, hinv.symm⟩
  · rintro ⟨inner, rfl⟩
    have hstep : ∀ (m d inner : Nat),
        (decodeHeadAux (m + 1) 0 (wrapLams m d false inner) d false).1 ≥ m := by
      intro m
      induction m with
      | zero => intro d inner; omega
      | succ m ih =>
        intro d inner
        simp only [wrapLams, Bool.false_eq_true, ↓reduceIte]
        have hnotlt : ¬ (3 * wrapLams m (d + 1) false inner + d < d) := by omega
        have hsub : 3 * wrapLams m (d + 1) false inner + d - d = 3 * wrapLams m (d + 1) false inner := by omega
        have hmod : (3 * wrapLams m (d + 1) false inner + d - d) % 3 = 0 := by rw [hsub]; omega
        have hdiv : (3 * wrapLams m (d + 1) false inner + d - d) / 3 = wrapLams m (d + 1) false inner := by
          rw [hsub]; omega
        rw [decodeHeadAux]
        simp only [Bool.false_eq_true, ↓reduceIte, eq_false hnotlt, hmod, hdiv]
        -- Shift k=1 out of decodeHeadAux (m + 1) 1 ...
        have hshift : ∀ (steps k1 k2 n d : Nat),
            (decodeHeadAux steps (k1 + k2) n d false).1 = k1 + (decodeHeadAux steps k2 n d false).1 := by
          intro steps
          induction steps with
          | zero =>
            intro k1 k2 n d
            simp only [decodeHeadAux]
            cases gammaDecode n with
            | mk extra _ => dsimp only; omega
          | succ s ihs =>
            intro k1 k2 n d
            simp only [decodeHeadAux, Bool.false_eq_true, ↓reduceIte]
            split
            · rfl
            · split
              · have := ihs k1 (k2 + 1) ((n - d) / 3) (d + 1)
                have hk : k1 + k2 + 1 = k1 + (k2 + 1) := by omega
                rw [hk, this]
              · split <;> rfl
        have hs := hshift (m + 1) 1 0 (wrapLams m (d + 1) false inner) (d + 1)
        simp only [Nat.add_zero] at hs
        rw [hs]
        have := ih (d + 1) inner
        omega
    exact hstep 7 1 inner

private theorem decodeHead_ge6_iff_exists_wrap6 (q : Nat) :
    6 ≤ (decodeHead q 2 false).1 ↔ ∃ inner : Nat, q = wrapLams 6 2 false inner := by
  constructor
  · intro hk
    have hinv := encodeHead_decodeHead q 2 false
    cases hd : decodeHead q 2 false with
    | mk k rest =>
      cases rest with
      | mk kind acc =>
        rw [hd] at hk hinv
        dsimp only at hk hinv
        unfold encodeHead encodeHeadWith at hinv
        dsimp only at hinv
        have hmin : 6 ≤ min k GAMMA := by unfold GAMMA; omega
        have hsplit : min k GAMMA = 6 + (min k GAMMA - 6) := by omega
        have hwrap_add : ∀ (a b d acc : Nat),
            wrapLams (a + b) d false acc = wrapLams a d false (wrapLams b (d + a) false acc) := by
          intro a
          induction a with
          | zero => intro b d acc; simp [wrapLams]
          | succ a ih =>
            intro b d acc
            have hstep : a + 1 + b = (a + b) + 1 := by omega
            rw [hstep, wrapLams, wrapLams, ih b (d + 1) acc]
            have hd' : d + 1 + a = d + (a + 1) := by omega
            rw [hd']
        rw [hsplit, hwrap_add] at hinv
        exact ⟨_, hinv.symm⟩
  · rintro ⟨inner, rfl⟩
    have hshift : ∀ (steps k1 k2 n d : Nat),
        (decodeHeadAux steps (k1 + k2) n d false).1 = k1 + (decodeHeadAux steps k2 n d false).1 := by
      intro steps
      induction steps with
      | zero =>
        intro k1 k2 n d
        simp only [decodeHeadAux]
        cases gammaDecode n with
        | mk extra _ => dsimp only; omega
      | succ s ihs =>
        intro k1 k2 n d
        simp only [decodeHeadAux, Bool.false_eq_true, ↓reduceIte]
        split
        · rfl
        · split
          · have := ihs k1 (k2 + 1) ((n - d) / 3) (d + 1)
            have hk : k1 + k2 + 1 = k1 + (k2 + 1) := by omega
            rw [hk, this]
          · split <;> rfl
    have hstep : ∀ (m r d inner : Nat),
        (decodeHeadAux (m + r) 0 (wrapLams m d false inner) d false).1 ≥ m := by
      intro m
      induction m with
      | zero => intro r d inner; omega
      | succ m ih =>
        intro r d inner
        have hadd : m + 1 + r = (m + r) + 1 := by omega
        rw [hadd]
        simp only [wrapLams, Bool.false_eq_true, ↓reduceIte]
        have hnotlt : ¬ (3 * wrapLams m (d + 1) false inner + d < d) := by omega
        have hsub : 3 * wrapLams m (d + 1) false inner + d - d = 3 * wrapLams m (d + 1) false inner := by omega
        have hmod : (3 * wrapLams m (d + 1) false inner + d - d) % 3 = 0 := by rw [hsub]; omega
        have hdiv : (3 * wrapLams m (d + 1) false inner + d - d) / 3 = wrapLams m (d + 1) false inner := by
          rw [hsub]; omega
        rw [decodeHeadAux]
        simp only [Bool.false_eq_true, ↓reduceIte, eq_false hnotlt, hmod, hdiv]
        have hs := hshift (m + r) 1 0 (wrapLams m (d + 1) false inner) (d + 1)
        simp only [Nat.add_zero] at hs
        rw [hs]
        have := ih r (d + 1) inner
        omega
    exact hstep 6 2 2 inner

/-- **Theorem 5 (`lam1_packed_iff`)**: Exact characterization of the `LAM1_PACKED = (7108, 2187)`
    guard in `affine.rs`: a depth-1 term `q` triggers gamma-packed λ-encoding when wrapped in one
    additional λ (`k + 1 ≥ 8`, i.e., `k ≥ 7`) iff `7108 ≤ q ∧ (q - 7108) % 2187 = 0`. -/
theorem lam1_packed_iff (q : Nat) :
    7 ≤ (decodeHead q 1 false).1 ↔ 7108 ≤ q ∧ (q - 7108) % 2187 = 0 := by
  rw [decodeHead_ge7_iff_exists_wrap7]
  constructor
  · rintro ⟨inner, rfl⟩
    rw [wrapLams_7_1_false]
    omega
  · rintro ⟨hge, hmod⟩
    refine ⟨(q - 7108) / 2187, ?_⟩
    rw [wrapLams_7_1_false]
    omega

/-- **Theorem 6 (`redirect_lam1_sound`)**: Soundness of `RuleAction::RedirectLam1` (`target = 3 * q`):
    whenever `q` does NOT trigger `LAM1_PACKED`, wrapping the depth-1 decoded header in one outer
    λ encodes at depth 0 to `3 * q` (and `decodeHead (3 * q) 0 false` recovers `(k + 1, kind, acc)`). -/
theorem redirect_lam1_sound (q : Nat) (hnot : ¬ (7108 ≤ q ∧ (q - 7108) % 2187 = 0)) :
    let (k, kind, acc) := decodeHead q 1 false
    decodeHead (3 * q) 0 false = (k + 1, kind, acc) := by
  have hk_lt : (decodeHead q 1 false).1 < 7 := by
    have hiff := lam1_packed_iff q
    by_cases hge : 7 ≤ (decodeHead q 1 false).1
    · exact absurd (hiff.mp hge) hnot
    · omega
  have hval := decodeHead_valid q 1 false
  have hinv := encodeHead_decodeHead q 1 false
  cases hd : decodeHead q 1 false with
  | mk k rest =>
    cases rest with
    | mk kind acc =>
      rw [hd] at hk_lt hval hinv
      dsimp only at hk_lt hval hinv ⊢
      have henc : encodeHead (k + 1) kind 0 false acc = 3 * q := by
        rw [← hinv]
        unfold encodeHead encodeHeadWith GAMMA
        have hnot1 : ¬ (8 ≤ k) := by omega
        have hnot2 : ¬ (8 ≤ k + 1) := by omega
        have hmin1 : min k 8 = k := by omega
        have hmin2 : min (k + 1) 8 = k + 1 := by omega
        have hD : 0 + (k + 1) = 1 + k := by omega
        simp only [decide_eq_false hnot1, decide_eq_false hnot2, Bool.false_eq_true, ↓reduceIte,
          hmin1, hmin2, hD, wrapLams, Nat.add_zero]
      have hval' : ValidHead (k + 1) kind 0 false acc := by
        cases kind with
        | var v =>
          have hD : 0 + (k + 1) = 1 + k := by omega
          dsimp only [ValidHead] at hval ⊢
          rw [hD]; exact hval
        | app => trivial
        | nat c => exact hval
      rw [← henc]
      exact decodeHead_encodeHead (k + 1) kind 0 false acc hval'

/-- **Theorem 7 (`redirect_lam2_sound`)**: Soundness of `RuleAction::RedirectLam2`
    (`target = 9 * q + 3`): whenever `q` does NOT trigger `LAM2_PACKED = (2369, 729)`, wrapping
    the depth-2 decoded header in two outer λs encodes at depth 0 to `9 * q + 3`. -/
theorem redirect_lam2_sound (q : Nat) (hnot : ¬ (2369 ≤ q ∧ (q - 2369) % 729 = 0)) :
    let (k, kind, acc) := decodeHead q 2 false
    decodeHead (9 * q + 3) 0 false = (k + 2, kind, acc) := by
  have hk_lt : (decodeHead q 2 false).1 < 6 := by
    have hiff := decodeHead_ge6_iff_exists_wrap6 q
    by_cases hge : 6 ≤ (decodeHead q 2 false).1
    · exfalso
      rcases hiff.mp hge with ⟨inner, hq⟩
      rw [wrapLams_6_2_false] at hq
      exact hnot ⟨by omega, by omega⟩
    · omega
  have hval := decodeHead_valid q 2 false
  have hinv := encodeHead_decodeHead q 2 false
  cases hd : decodeHead q 2 false with
  | mk k rest =>
    cases rest with
    | mk kind acc =>
      rw [hd] at hk_lt hval hinv
      dsimp only at hk_lt hval hinv ⊢
      have henc : encodeHead (k + 2) kind 0 false acc = 9 * q + 3 := by
        rw [← hinv]
        unfold encodeHead encodeHeadWith GAMMA
        have hnot1 : ¬ (8 ≤ k) := by omega
        have hnot2 : ¬ (8 ≤ k + 2) := by omega
        have hmin1 : min k 8 = k := by omega
        have hmin2 : min (k + 2) 8 = k + 2 := by omega
        have hD : 0 + (k + 2) = 2 + k := by omega
        simp only [decide_eq_false hnot1, decide_eq_false hnot2, Bool.false_eq_true, ↓reduceIte,
          hmin1, hmin2, hD, wrapLams, Nat.zero_add, Nat.add_zero, Nat.reduceAdd]
        omega
      have hval' : ValidHead (k + 2) kind 0 false acc := by
        cases kind with
        | var v =>
          have hD : 0 + (k + 2) = 2 + k := by omega
          dsimp only [ValidHead] at hval ⊢
          rw [hD]; exact hval
        | app => trivial
        | nat c => exact hval
      rw [← henc]
      exact decodeHead_encodeHead (k + 2) kind 0 false acc hval'

/-! ## Self-Contained Extended Euclidean Algorithm & Affine Intersection / Bucket Completeness -/

/-- Self-contained extended Euclidean algorithm returning `(x, y) : Int × Int` such that
    `(u : Int) * x + (v : Int) * y = (Nat.gcd u v : Int)`. -/
def bezout (u v : Nat) : Int × Int :=
  if hv : v = 0 then (1, 0)
  else
    have : u % v < v := Nat.mod_lt u (by omega)
    let (x', y') := bezout v (u % v)
    (y', x' - ((u / v : Nat) : Int) * y')
termination_by v

private theorem bezout_spec :
    ∀ (v u : Nat),
      let (x, y) := bezout u v
      (u : Int) * x + (v : Int) * y = (Nat.gcd u v : Int) := by
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
    intro u
    unfold bezout
    by_cases hv : v = 0
    · subst hv; simp
    · simp only [hv, ↓reduceDIte]
      have hlt : u % v < v := Nat.mod_lt u (by omega)
      have hrec := ih (u % v) hlt v
      cases hb : bezout v (u % v) with
      | mk x' y' =>
        rw [hb] at hrec
        dsimp only at hrec ⊢
        have hgcd : Nat.gcd u v = Nat.gcd v (u % v) := by
          rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
        have hdm : (u : Int) = (v : Int) * ((u / v : Nat) : Int) + ((u % v : Nat) : Int) := by
          have hnat := Nat.div_add_mod u v
          omega
        rw [hgcd, ← hrec]
        have h1 : (u : Int) * y' + (v : Int) * (x' - ((u / v : Nat) : Int) * y') =
            (v : Int) * x' + ((u : Int) - (v : Int) * ((u / v : Nat) : Int)) * y' := by
          rw [Int.mul_sub, Int.sub_mul, ← Int.mul_assoc]
          have hcomm : (v : Int) * ((u / v : Nat) : Int) * y' =
              (v : Int) * (((u / v : Nat) : Int) * y') := Int.mul_assoc _ _ _
          omega
        have h2 : (u : Int) - (v : Int) * ((u / v : Nat) : Int) = ((u % v : Nat) : Int) := by omega
        rw [h1, h2]

/-- **Theorem 8 (`affine_intersect_iff`)**: Two positive-stride affine progressions `a₁ + b₁ * x`
    and `a₂ + b₂ * y` intersect in `ℕ` iff `a₁ ≡ a₂ (mod gcd(b₁, b₂))`. -/
theorem affine_intersect_iff (a₁ b₁ a₂ b₂ : Nat) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    (∃ x y : Nat, a₁ + b₁ * x = a₂ + b₂ * y) ↔ a₁ % Nat.gcd b₁ b₂ = a₂ % Nat.gcd b₁ b₂ := by
  let g := Nat.gcd b₁ b₂
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b₂ hb₁
  have hg1 : g ∣ b₁ := Nat.gcd_dvd_left b₁ b₂
  have hg2 : g ∣ b₂ := Nat.gcd_dvd_right b₁ b₂
  constructor
  · rintro ⟨x, y, heq⟩
    rcases hg1 with ⟨q₁, hq₁⟩
    rcases hg2 with ⟨q₂, hq₂⟩
    have hL : (a₁ + b₁ * x) % g = a₁ % g := by
      rw [hq₁, Nat.mul_assoc, Nat.add_mul_mod_self_left]
    have hR : (a₂ + b₂ * y) % g = a₂ % g := by
      rw [hq₂, Nat.mul_assoc, Nat.add_mul_mod_self_left]
    rw [← hL, ← hR, heq]
  · intro hmod
    change a₁ % g = a₂ % g at hmod
    have hbez := bezout_spec b₂ b₁
    cases hbp : bezout b₁ b₂ with
    | mk u v =>
      rw [hbp] at hbez
      dsimp only at hbez
      -- Write (a₂ : Int) - (a₁ : Int) = k * g
      have hk_exists : ∃ k : Int, (a₂ : Int) - (a₁ : Int) = k * (g : Int) := by
        have h1 : (a₁ : Int) = (g : Int) * ((a₁ / g : Nat) : Int) + ((a₁ % g : Nat) : Int) := by
          have := Nat.div_add_mod a₁ g; omega
        have h2 : (a₂ : Int) = (g : Int) * ((a₂ / g : Nat) : Int) + ((a₂ % g : Nat) : Int) := by
          have := Nat.div_add_mod a₂ g; omega
        refine ⟨((a₂ / g : Nat) : Int) - ((a₁ / g : Nat) : Int), ?_⟩
        rw [Int.sub_mul, h1, h2, hmod]
        have hc1 : ((a₂ / g : Nat) : Int) * (g : Int) = (g : Int) * ((a₂ / g : Nat) : Int) :=
          Int.mul_comm _ _
        have hc2 : ((a₁ / g : Nat) : Int) * (g : Int) = (g : Int) * ((a₁ / g : Nat) : Int) :=
          Int.mul_comm _ _
        omega
      rcases hk_exists with ⟨k, hk⟩
      let x0 : Int := k * u
      let y0 : Int := -(k * v)
      have hsol_int : (a₁ : Int) + (b₁ : Int) * x0 = (a₂ : Int) + (b₂ : Int) * y0 := by
        have hmul : (b₁ : Int) * x0 - (b₂ : Int) * y0 = k * (g : Int) := by
          calc
            (b₁ : Int) * (k * u) - (b₂ : Int) * (-(k * v))
                = k * ((b₁ : Int) * u + (b₂ : Int) * v) := by
                  rw [Int.mul_neg, Int.sub_neg, Int.mul_add]
                  have h1 : (b₁ : Int) * (k * u) = k * ((b₁ : Int) * u) := by
                    rw [← Int.mul_assoc, Int.mul_comm (b₁ : Int) k, Int.mul_assoc]
                  have h2 : (b₂ : Int) * (k * v) = k * ((b₂ : Int) * v) := by
                    rw [← Int.mul_assoc, Int.mul_comm (b₂ : Int) k, Int.mul_assoc]
                  rw [h1, h2]
            _   = k * (g : Int) := by rw [hbez]
        omega
      -- Shift (x0, y0) by t * (b₂, b₁) so both become nonnegative Ints
      let t : Int := (Int.natAbs x0 + Int.natAbs y0 : Nat)
      let xI : Int := x0 + t * (b₂ : Int)
      let yI : Int := y0 + t * (b₁ : Int)
      have hx_nonneg : 0 ≤ xI := by
        have h1 : (Int.natAbs x0 : Int) ≤ t := by omega
        have h2 : t * 1 ≤ t * (b₂ : Int) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        have h3 : -(Int.natAbs x0 : Int) ≤ x0 := by omega
        omega
      have hy_nonneg : 0 ≤ yI := by
        have h1 : (Int.natAbs y0 : Int) ≤ t := by omega
        have h2 : t * 1 ≤ t * (b₁ : Int) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        have h3 : -(Int.natAbs y0 : Int) ≤ y0 := by omega
        omega
      refine ⟨xI.toNat, yI.toNat, ?_⟩
      have hx_eq : ((xI.toNat : Nat) : Int) = xI := Int.toNat_of_nonneg hx_nonneg
      have hy_eq : ((yI.toNat : Nat) : Int) = yI := Int.toNat_of_nonneg hy_nonneg
      have hbal : (b₁ : Int) * (t * (b₂ : Int)) = (b₂ : Int) * (t * (b₁ : Int)) := by
        rw [← Int.mul_assoc, Int.mul_comm (b₁ : Int) t, Int.mul_assoc, Int.mul_comm (b₁ : Int) (b₂ : Int),
          ← Int.mul_assoc, Int.mul_comm t (b₂ : Int), Int.mul_assoc]
      have hfinal : ((a₁ + b₁ * xI.toNat : Nat) : Int) = ((a₂ + b₂ * yI.toNat : Nat) : Int) := by
        push_cast
        rw [hx_eq, hy_eq]
        dsimp only [xI, yI]
        rw [Int.mul_add, Int.mul_add, hbal]
        omega
      exact Int.ofNat.inj hfinal

/-- **Theorem 9 (`affine_bucket_complete`)**: Completeness of `affine.rs`'s mod-`m` (`m = 216`)
    bucket indexing: every element `a + b * q` lands in one of the `m / gcd(b, m)` buckets
    `(a + k * gcd(b, m)) % m` inserted by `TableBuilder::finish`. -/
theorem affine_bucket_complete (a b m q : Nat) (hm : 0 < m) :
    ∃ k, k < m / Nat.gcd b m ∧ (a + b * q) % m = (a + k * Nat.gcd b m) % m := by
  let g := Nat.gcd b m
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right b hm
  have hgb : g ∣ b := Nat.gcd_dvd_left b m
  have hgm : g ∣ m := Nat.gcd_dvd_right b m
  rcases hgb with ⟨b', hb'⟩
  rcases hgm with ⟨m', hm'⟩
  have hm'_eq : m / g = m' := by
    rw [hm', Nat.mul_div_cancel_left m' hg_pos]
  have hm'_pos : 0 < m' := by
    cases m' with
    | zero => simp at hm'; omega
    | succ _ => omega
  let k := (b' * q) % m'
  refine ⟨k, ?_, ?_⟩
  · rw [hm'_eq]; exact Nat.mod_lt (b' * q) hm'_pos
  · have hdm : m' * ((b' * q) / m') + k = b' * q := Nat.div_add_mod (b' * q) m'
    have hbq : b * q = k * g + m * ((b' * q) / m') := by
      calc
        b * q = g * (b' * q) := by rw [hb', Nat.mul_assoc]
        _     = g * (m' * ((b' * q) / m') + k) := by rw [hdm]
        _     = g * (m' * ((b' * q) / m')) + g * k := Nat.mul_add _ _ _
        _     = k * g + m * ((b' * q) / m') := by
                  rw [← Nat.mul_assoc, ← hm', Nat.mul_comm g k, Nat.add_comm]
    rw [hbq, ← Nat.add_assoc, Nat.add_mul_mod_self_left]

end Pimp.Affine
