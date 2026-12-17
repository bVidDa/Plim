import Pimp.Gamma
import Pimp.Eid

/-!
# Pimp `EID ↔ LID` Universal Domination Law (`Pimp.Interop`)

Machine-checked zero-`sorry`, zero-Mathlib, zero-custom-axiom proofs relating Pimp's `eid-v1`
encoder (`Pimp.Eid`) to Limb-TILC's `nuevo-lambda` LID encoder (`Limb/crates/limb-codec/src/lid.rs`):
- `LimbTerm`: Nat-free λ-calculus tree (with run-length `k` leading λs per node).
- `encodeHeadLid`, `encodeLidTree`, `encodeEidTree`: exact single-node and full-tree encoders.
- `encodeHeadLid_le_encodeHead`: monotonicity and header domination `encodeHeadLid ≤ encodeHead`.
- `eid_ge_lid_general`: generalized tree domination under arbitrary depth, hole flag, and continuations.
- `eid_ge_lid`: **Universal Domination Law** `LID_d(T) ≤ EID_d(T)` for all Nat-free trees `T` and depths `d`.
- `lid_lt_eid_K`, `lid_eq_eid_I`, `lid_eq_eid_II`: strict separation on `K = λx. λy. x` (`2 < 3`) and
  exact agreement on `I` (`0 = 0`) and `I I` (`1 = 1`).
-/

namespace Pimp.Interop

open Pimp.Gamma
open Pimp.Eid

/-- Nat-free Limb node head kind (`var` or `app`). -/
inductive LimbHeadKind where
  | var (v : Nat)
  | app
  deriving DecidableEq, Repr

/-- Embed a `LimbHeadKind` into Pimp's `HeadKind`. -/
def LimbHeadKind.toHeadKind : LimbHeadKind → HeadKind
  | .var v => .var v
  | .app   => .app

/-- Nat-free λ-calculus tree with run-length leading λ counts `k` per node (matching Limb's `Node`). -/
inductive LimbTerm where
  | var (k v : Nat)
  | app (k : Nat) (l r : LimbTerm)
  deriving DecidableEq, Repr

/-- Limb `nuevo-lambda` payload encoder at final depth `D = d + k` (matching `lid.rs::emit`). -/
def encodePayloadLid (kind : LimbHeadKind) (D : Nat) (packed more : Bool) (acc : Nat) : Nat :=
  if more then
    let base := if packed then D + 1 else D + 2
    match kind with
    | .var v => base * acc + v
    | .app   => base * acc + (if packed then D else D + 1)
  else
    match kind with
    | .var v => v
    | .app   => if packed then D + acc else D + 2 * acc + 1

/-- Limb `nuevo-lambda` prefix λ wrapper (matching `lid.rs::emit`, base `2` terminal / `d + 2` non-terminal). -/
def wrapLamsLid : Nat → Nat → Bool → Nat → Nat
  | 0, _, _, acc => acc
  | steps + 1, d, more, acc =>
      let inner := wrapLamsLid steps (d + 1) more acc
      if more then (d + 2) * inner + d else 2 * inner + d

/-- Full Limb `nuevo-lambda` node-header encoder (covering `k < GAMMA` and `k ≥ GAMMA`). -/
def encodeHeadLid (k : Nat) (kind : LimbHeadKind) (d : Nat) (more : Bool) (acc : Nat) : Nat :=
  let D := d + k
  let packed := decide (GAMMA ≤ k)
  let payload := encodePayloadLid kind D packed more acc
  let afterGamma := if packed then gammaEncode (k - GAMMA) payload else payload
  wrapLamsLid (min k GAMMA) d more afterGamma

/-- Full preorder Limb LID tree encoder with continuation flag `more` and remainder `acc`. -/
def encodeLidTree : LimbTerm → Nat → Bool → Nat → Nat
  | .var k v, d, more, acc => encodeHeadLid k (.var v) d more acc
  | .app k l r, d, more, acc =>
      let D := d + k
      let accR := encodeLidTree r D more acc
      let accL := encodeLidTree l D true accR
      encodeHeadLid k .app d more accL

/-- Full preorder Pimp EID tree encoder on Nat-free trees with continuation flag `more` and remainder `acc`. -/
def encodeEidTree : LimbTerm → Nat → Bool → Nat → Nat
  | .var k v, d, more, acc => encodeHead k (.var v) d more acc
  | .app k l r, d, more, acc =>
      let D := d + k
      let accR := encodeEidTree r D more acc
      let accL := encodeEidTree l D true accR
      encodeHead k .app d more accL

/-- Top-level Limb `LID_d(T)` rank of a Nat-free tree `T` at binder depth `d`. -/
def encodeLid (t : LimbTerm) (d : Nat) : Nat :=
  encodeLidTree t d false 0

/-- Top-level Pimp `EID_d(T)` rank of a Nat-free tree `T` at binder depth `d`. -/
def encodeEid (t : LimbTerm) (d : Nat) : Nat :=
  encodeEidTree t d false 0

private theorem gammaEncode_mono_rem (v : Nat) {r₁ r₂ : Nat} (h : r₁ ≤ r₂) :
    gammaEncode v r₁ ≤ gammaEncode v r₂ := by
  rw [gammaEncode_affine v r₁, gammaEncode_affine v r₂]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _

private theorem wrapLamsLid_le_wrapLams :
    ∀ (steps d : Nat) (more : Bool) {a₁ a₂ : Nat},
      a₁ ≤ a₂ → wrapLamsLid steps d more a₁ ≤ wrapLams steps d more a₂
  | 0, _, _, _, _, h => h
  | steps + 1, d, more, _, _, h => by
      have ih := wrapLamsLid_le_wrapLams steps (d + 1) more h
      cases more with
      | true =>
        simp only [wrapLamsLid, wrapLams, ↓reduceIte]
        have hmul := Nat.mul_le_mul (show d + 2 ≤ d + 3 by omega) ih
        omega
      | false =>
        simp only [wrapLamsLid, wrapLams, Bool.false_eq_true, ↓reduceIte]
        have hmul := Nat.mul_le_mul (show 2 ≤ 3 by omega) ih
        omega

private theorem encodePayloadLid_le_encodePayload
    (kind : LimbHeadKind) (D : Nat) (packed more : Bool) {acc₁ acc₂ : Nat} (h : acc₁ ≤ acc₂) :
    encodePayloadLid kind D packed more acc₁ ≤ encodePayload kind.toHeadKind D packed more acc₂ := by
  cases more with
  | true =>
    cases packed with
    | true =>
      cases kind with
      | var v =>
        simp only [encodePayloadLid, encodePayload, LimbHeadKind.toHeadKind, ↓reduceIte]
        have hmul := Nat.mul_le_mul (show D + 1 ≤ D + 2 by omega) h
        omega
      | app =>
        simp only [encodePayloadLid, encodePayload, LimbHeadKind.toHeadKind, ↓reduceIte]
        have hmul := Nat.mul_le_mul (show D + 1 ≤ D + 2 by omega) h
        omega
    | false =>
      cases kind with
      | var v =>
        simp only [encodePayloadLid, encodePayload, LimbHeadKind.toHeadKind,
          Bool.false_eq_true, ↓reduceIte]
        have hmul := Nat.mul_le_mul (show D + 2 ≤ D + 3 by omega) h
        omega
      | app =>
        simp only [encodePayloadLid, encodePayload, LimbHeadKind.toHeadKind,
          Bool.false_eq_true, ↓reduceIte]
        have hmul := Nat.mul_le_mul (show D + 2 ≤ D + 3 by omega) h
        omega
  | false =>
    cases packed with
    | true =>
      cases kind with
      | var v =>
        simp only [encodePayloadLid, encodePayload, LimbHeadKind.toHeadKind,
          Bool.false_eq_true, ↓reduceIte]
        exact Nat.le_refl v
      | app =>
        simp only [encodePayloadLid, encodePayload, LimbHeadKind.toHeadKind,
          Bool.false_eq_true, ↓reduceIte]
        omega
    | false =>
      cases kind with
      | var v =>
        simp only [encodePayloadLid, encodePayload, LimbHeadKind.toHeadKind,
          Bool.false_eq_true, ↓reduceIte]
        exact Nat.le_refl v
      | app =>
        simp only [encodePayloadLid, encodePayload, LimbHeadKind.toHeadKind,
          Bool.false_eq_true, ↓reduceIte]
        omega

/-- **Theorem 1 (`encodeHeadLid_le_encodeHead`)**: Single-node header domination & monotonicity:
    for all `k, kind, d, more` and `acc₁ ≤ acc₂`, `encodeHeadLid ≤ encodeHead`. -/
theorem encodeHeadLid_le_encodeHead (k : Nat) (kind : LimbHeadKind) (d : Nat) (more : Bool)
    {acc₁ acc₂ : Nat} (h : acc₁ ≤ acc₂) :
    encodeHeadLid k kind d more acc₁ ≤ encodeHead k kind.toHeadKind d more acc₂ := by
  unfold encodeHeadLid encodeHead encodeHeadWith
  dsimp only
  apply wrapLamsLid_le_wrapLams
  cases decide (GAMMA ≤ k) with
  | true =>
    simp only [↓reduceIte]
    exact gammaEncode_mono_rem (k - GAMMA) (encodePayloadLid_le_encodePayload kind (d + k) true more h)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact encodePayloadLid_le_encodePayload kind (d + k) false more h

/-- **Theorem 2 (`eid_ge_lid_general`)**: Generalized tree domination across arbitrary depths,
    continuation flags, and monotone continuations `acc₁ ≤ acc₂`. -/
theorem eid_ge_lid_general :
    ∀ (t : LimbTerm) (d : Nat) (more : Bool) {acc₁ acc₂ : Nat},
      acc₁ ≤ acc₂ → encodeLidTree t d more acc₁ ≤ encodeEidTree t d more acc₂
  | .var k v, d, more, _, _, h =>
      encodeHeadLid_le_encodeHead k (.var v) d more h
  | .app k l r, d, more, _, _, h => by
      simp only [encodeLidTree, encodeEidTree]
      have hr := eid_ge_lid_general r (d + k) more h
      have hl := eid_ge_lid_general l (d + k) true hr
      exact encodeHeadLid_le_encodeHead k .app d more hl

/-- **Theorem 3 (`eid_ge_lid`)**: Universal Domination Law:
    for EVERY Nat-free λ-calculus tree `T` and EVERY binder depth `d`, `LID_d(T) ≤ EID_d(T)`. -/
theorem eid_ge_lid (t : LimbTerm) (d : Nat) :
    encodeLid t d ≤ encodeEid t d :=
  eid_ge_lid_general t d false (Nat.le_refl 0)

/-- **Theorem 4 (`lid_lt_eid_K`)**: Strict separation on `K = λx. λy. x`: `LID(K) = 2 < 3 = EID(K)`. -/
theorem lid_lt_eid_K :
    encodeLid (.var 2 0) 0 = 2 ∧ encodeEid (.var 2 0) 0 = 3 ∧
      encodeLid (.var 2 0) 0 < encodeEid (.var 2 0) 0 := by
  decide

/-- Exact agreement on `I = λx. x`: `LID(I) = 0 = EID(I)`. -/
theorem lid_eq_eid_I :
    encodeLid (.var 1 0) 0 = 0 ∧ encodeEid (.var 1 0) 0 = 0 := by
  decide

/-- Exact agreement on `I I`: `LID(I I) = 1 = EID(I I)`. -/
theorem lid_eq_eid_II :
    encodeLid (.app 0 (.var 1 0) (.var 1 0)) 0 = 1 ∧
      encodeEid (.app 0 (.var 1 0) (.var 1 0)) 0 = 1 := by
  decide

end Pimp.Interop
