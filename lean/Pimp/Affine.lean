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

end Pimp.Affine
