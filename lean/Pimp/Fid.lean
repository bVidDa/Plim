import Pimp.Gamma

/-!
# Pimp `fid-v1` Function Header Codec & Bijection (`Pimp.Fid`)

Machine-checked zero-`sorry`, zero-axiom proofs of the `fid-v1` header bijection
`ℕ ↔ ℕ × ℕ × ℕ × ℕ` (`(k, s, m - 1, body)`), the `FID (8 * eid)` wrapper law,
and the `docs/FORMAT.md` golden function header vectors.
-/

namespace Pimp.Fid

open Pimp.Gamma

/-- Decode a `fid-v1` header into `(k, s, m - 1, body)` via three nested Elias-gamma decodes. -/
def decodeFidHeader (fid : Nat) : Nat × Nat × Nat × Nat :=
  let (k, n1) := gammaDecode fid
  let (s, n2) := gammaDecode n1
  let (m1, body) := gammaDecode n2
  (k, s, m1, body)

/-- Encode a `fid-v1` header `(k, s, m - 1, body)` via three nested Elias-gamma encodes. -/
def encodeFidHeader (k s m1 body : Nat) : Nat :=
  gammaEncode k (gammaEncode s (gammaEncode m1 body))

/-- Full general left-inverse for `fid-v1` headers (for all `k, s, m1, body : Nat`). -/
theorem decodeFidHeader_encodeFidHeader (k s m1 body : Nat) :
    decodeFidHeader (encodeFidHeader k s m1 body) = (k, s, m1, body) := by
  unfold decodeFidHeader encodeFidHeader
  simp only [gammaDecode_gammaEncode]

/-- Full general right-inverse for `fid-v1` headers (for all `fid : Nat`). -/
theorem encodeFidHeader_decodeFidHeader (fid : Nat) :
    let (k, s, m1, body) := decodeFidHeader fid
    encodeFidHeader k s m1 body = fid := by
  unfold decodeFidHeader encodeFidHeader
  have h1 := gammaEncode_gammaDecode fid
  cases hg1 : gammaDecode fid with
  | mk k n1 =>
    rw [hg1] at h1
    have h2 := gammaEncode_gammaDecode n1
    cases hg2 : gammaDecode n1 with
    | mk s n2 =>
      rw [hg2] at h2
      have h3 := gammaEncode_gammaDecode n2
      cases hg3 : gammaDecode n2 with
      | mk m1 body =>
        rw [hg3] at h3
        dsimp only at h1 h2 h3 ⊢
        rw [hg2, hg3]
        dsimp only
        rw [h3, h2, h1]

/-- Exact `FID (8 * eid)` wrapper law: unpacks to `(k = 0, s = 0, m - 1 = 0, body = eid)`. -/
theorem fid_wrapper_law (eid : Nat) :
    decodeFidHeader (8 * eid) = (0, 0, 0, eid) := by
  unfold decodeFidHeader
  have h1 : 8 * eid = 2 * (4 * eid) := by omega
  have h2 : 4 * eid = 2 * (2 * eid) := by omega
  simp only [h1, h2, gammaDecode_even]

theorem gammaEncode_one_zero : gammaEncode 1 0 = 1 := by
  unfold gammaEncode
  have hlog : ilog2 2 = 1 := by
    rw [ilog2]; simp only [Nat.reduceLeDiff, ↓reduceIte]
    rw [ilog2]; simp
  simp [hlog]

theorem gammaDecode_one : gammaDecode 1 = (1, 0) := by
  have h := gammaDecode_gammaEncode 1 0
  rwa [gammaEncode_one_zero] at h

/-- Golden vector `FID 0`: `(k = 0, s = 0, m = 1, body = 0)`. -/
theorem golden_fid_0 : decodeFidHeader 0 = (0, 0, 0, 0) :=
  fid_wrapper_law 0

/-- Golden vector `FID 1`: `(k = 1, s = 0, m = 1, body = 0)`. -/
theorem golden_fid_1 : decodeFidHeader 1 = (1, 0, 0, 0) := by
  unfold decodeFidHeader
  have hz : gammaDecode 0 = (0, 0) := gammaDecode_even 0
  simp only [gammaDecode_one, hz]

/-- Golden vector `FID 2`: `(k = 0, s = 1, m = 1, body = 0)`. -/
theorem golden_fid_2 : decodeFidHeader 2 = (0, 1, 0, 0) := by
  unfold decodeFidHeader
  have hd2 : gammaDecode 2 = (0, 1) := gammaDecode_even 1
  have hz : gammaDecode 0 = (0, 0) := gammaDecode_even 0
  simp only [hd2, gammaDecode_one, hz]

/-- Golden vector `FID 4`: `(k = 0, s = 0, m = 2, body = 0)`. -/
theorem golden_fid_4 : decodeFidHeader 4 = (0, 0, 1, 0) := by
  unfold decodeFidHeader
  have hd4 : gammaDecode 4 = (0, 2) := gammaDecode_even 2
  have hd2 : gammaDecode 2 = (0, 1) := gammaDecode_even 1
  simp only [hd4, hd2, gammaDecode_one]

end Pimp.Fid
