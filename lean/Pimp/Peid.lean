import Pimp.Gamma
import Pimp.Fid

/-!
# Pimp `peid`/`pfid` PID-Table Delta-Gap Codec & Bijection (`Pimp.Peid`)

Machine-checked zero-`sorry`, zero-axiom proofs of the `peid`/`pfid` header bijections:
- Strictly increasing positive PID list predicate `ValidPids : List Nat → Prop`.
- Exact Elias-gamma delta-gap codec `encodePidTable` / `decodePidTable`
  (`p = pids.length`, `g_0 = P_0 - 1`, `g_i = P_i - P_{i-1} - 1`).
- Full general two-sided bijections for both `peid` (`decodePidTable_encodePidTable`,
  `encodePidTable_decodePidTable`) and `pfid` (`decodePfidHeader_encodePfidHeader`,
  `encodePfidHeader_decodePfidHeader`).
- Exact empty-PID-table laws (`peid_empty_law`, `decodePidTable_empty`) and
  `PEID 1 = ([1], 0)` (`peid_one_pid`).
-/

namespace Pimp.Peid

open Pimp.Gamma
open Pimp.Fid

/-- Strictly increasing list of natural numbers all strictly greater than `prev`. -/
def StrictlyIncreasingAbove : Nat → List Nat → Prop
  | _, [] => True
  | prev, x :: xs => prev < x ∧ StrictlyIncreasingAbove x xs

/-- Strictly increasing positive PID list (`1 ≤ P_0 < P_1 < ... < P_{p-1}`). -/
def ValidPids (pids : List Nat) : Prop :=
  StrictlyIncreasingAbove 0 pids

/-- Delta-gap encoder for a list of PIDs strictly above `prev`, wrapping `body`. -/
def encodeGaps (prev : Nat) : List Nat → Nat → Nat
  | [], body => body
  | x :: xs, body =>
      let gap := x - prev - 1
      gammaEncode gap (encodeGaps x xs body)

/-- Delta-gap decoder reading `count` PIDs strictly above `prev` and returning `(pids, body)`. -/
def decodeGaps : Nat → Nat → Nat → List Nat × Nat
  | 0, _, n => ([], n)
  | count + 1, prev, n =>
      let (gap, n') := gammaDecode n
      let pid := prev + gap + 1
      let (rest, body) := decodeGaps count pid n'
      (pid :: rest, body)

/-- Encode a PID table and body into a single natural number (`peid` / `pfid` outer layer). -/
def encodePidTable (pids : List Nat) (body : Nat) : Nat :=
  gammaEncode pids.length (encodeGaps 0 pids body)

/-- Decode a natural number into `(pids, body)` (`peid` / `pfid` outer layer). -/
def decodePidTable (n : Nat) : List Nat × Nat :=
  let (count, n1) := gammaDecode n
  decodeGaps count 0 n1

private theorem decodeGaps_encodeGaps :
    ∀ (pids : List Nat) (prev body : Nat),
      StrictlyIncreasingAbove prev pids →
      decodeGaps pids.length prev (encodeGaps prev pids body) = (pids, body)
  | [], _, _, _ => rfl
  | x :: xs, prev, body, h => by
      have hlt : prev < x := h.1
      have hxs : StrictlyIncreasingAbove x xs := h.2
      simp only [List.length_cons, encodeGaps, decodeGaps, gammaDecode_gammaEncode]
      have hpid : prev + (x - prev - 1) + 1 = x := by omega
      rw [hpid, decodeGaps_encodeGaps xs x body hxs]

private theorem decodeGaps_spec :
    ∀ (count prev n : Nat),
      let (pids, body) := decodeGaps count prev n
      pids.length = count ∧ StrictlyIncreasingAbove prev pids ∧ encodeGaps prev pids body = n
  | 0, _, _ => ⟨rfl, trivial, rfl⟩
  | count + 1, prev, n => by
      simp only [decodeGaps]
      have hgam := gammaEncode_gammaDecode n
      cases hg : gammaDecode n with
      | mk gap n' =>
        rw [hg] at hgam
        dsimp only at hgam ⊢
        have ih := decodeGaps_spec count (prev + gap + 1) n'
        cases hd : decodeGaps count (prev + gap + 1) n' with
        | mk rest body =>
          rw [hd] at ih
          dsimp only at ih ⊢
          refine ⟨?_, ?_, ?_⟩
          · simp only [List.length_cons, ih.1]
          · exact ⟨by omega, ih.2.1⟩
          · simp only [encodeGaps]
            have hgap : prev + gap + 1 - prev - 1 = gap := by omega
            rw [hgap, ih.2.2, hgam]

/-- Full general left-inverse for `peid`/`pfid` PID tables (for all valid `pids` and all `body : Nat`). -/
theorem decodePidTable_encodePidTable (pids : List Nat) (body : Nat) (h : ValidPids pids) :
    decodePidTable (encodePidTable pids body) = (pids, body) := by
  unfold decodePidTable encodePidTable
  simp only [gammaDecode_gammaEncode]
  exact decodeGaps_encodeGaps pids 0 body h

/-- Every decoded PID table is strictly increasing and positive (`ValidPids`). -/
theorem decodePidTable_valid (n : Nat) : ValidPids (decodePidTable n).1 := by
  unfold decodePidTable ValidPids
  cases hg : gammaDecode n with
  | mk count n1 =>
    dsimp only
    have hspec := decodeGaps_spec count 0 n1
    cases hd : decodeGaps count 0 n1 with
    | mk pids body =>
      rw [hd] at hspec
      exact hspec.2.1

/-- Full general right-inverse for `peid`/`pfid` PID tables (for all `n : Nat`). -/
theorem encodePidTable_decodePidTable (n : Nat) :
    let (pids, body) := decodePidTable n
    encodePidTable pids body = n := by
  unfold decodePidTable encodePidTable
  have hgam := gammaEncode_gammaDecode n
  cases hg : gammaDecode n with
  | mk count n1 =>
    rw [hg] at hgam
    dsimp only at hgam ⊢
    have hspec := decodeGaps_spec count 0 n1
    cases hd : decodeGaps count 0 n1 with
    | mk pids body =>
      rw [hd] at hspec
      dsimp only at hspec ⊢
      rw [hspec.1, hspec.2.2, hgam]

/-- Exact empty-PID-table encoding law: `encodePidTable [] body = 2 * body`. -/
theorem peid_empty_law (body : Nat) : encodePidTable [] body = 2 * body := by
  unfold encodePidTable encodeGaps
  exact gammaEncode_zero body

/-- Exact empty-PID-table decoding law: `decodePidTable (2 * body) = ([], body)`. -/
theorem decodePidTable_empty (body : Nat) : decodePidTable (2 * body) = ([], body) := by
  rw [← peid_empty_law body]
  exact decodePidTable_encodePidTable [] body trivial

/-- Exact golden vector: `PEID 1 = ([1], 0)` (representing PID `[1]` with body `Var(0)`). -/
theorem peid_one_pid : decodePidTable 1 = ([1], 0) := by
  unfold decodePidTable
  have hz : gammaDecode 0 = (0, 0) := gammaDecode_even 0
  simp only [gammaDecode_one, decodeGaps, hz]

/-- Encode a full `pfid` header `(pids, k, s, m - 1, body)`. -/
def encodePfidHeader (pids : List Nat) (k s m1 body : Nat) : Nat :=
  encodePidTable pids (encodeFidHeader k s m1 body)

/-- Decode a full `pfid` header into `(pids, k, s, m - 1, body)`. -/
def decodePfidHeader (pfid : Nat) : List Nat × Nat × Nat × Nat × Nat :=
  let (pids, fid) := decodePidTable pfid
  let (k, s, m1, body) := decodeFidHeader fid
  (pids, k, s, m1, body)

/-- Full general left-inverse for `pfid` headers. -/
theorem decodePfidHeader_encodePfidHeader (pids : List Nat) (k s m1 body : Nat)
    (h : ValidPids pids) :
    decodePfidHeader (encodePfidHeader pids k s m1 body) = (pids, k, s, m1, body) := by
  unfold decodePfidHeader encodePfidHeader
  rw [decodePidTable_encodePidTable pids _ h]
  simp only [decodeFidHeader_encodeFidHeader]

/-- Full general right-inverse for `pfid` headers. -/
theorem encodePfidHeader_decodePfidHeader (pfid : Nat) :
    let (pids, k, s, m1, body) := decodePfidHeader pfid
    encodePfidHeader pids k s m1 body = pfid := by
  unfold decodePfidHeader encodePfidHeader
  have hp := encodePidTable_decodePidTable pfid
  cases hpt : decodePidTable pfid with
  | mk pids fid =>
    rw [hpt] at hp
    have hf := encodeFidHeader_decodeFidHeader fid
    cases hfd : decodeFidHeader fid with
    | mk k rest =>
      cases rest with
      | mk s rest2 =>
        cases rest2 with
        | mk m1 body =>
          rw [hfd] at hf
          dsimp only at hp hf ⊢
          rw [hfd]
          dsimp only
          rw [hf, hp]

/-! ## v0.6.0 Exact `peid` / `pfid` Affine Slice & Power-of-Two Stride Laws -/

/-- Power-of-two exponent of the delta-gap layer `encodeGaps prev pids`. -/
def pidGapsStrideExp (prev : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (2 * ilog2 ((x - prev - 1) + 1) + 1) + pidGapsStrideExp x xs

/-- Exact power-of-two exponent of the full PID-table layer `encodePidTable pids`. -/
def pidTableStrideExp (pids : List Nat) : Nat :=
  (2 * ilog2 (pids.length + 1) + 1) + pidGapsStrideExp 0 pids

/-- Exact affine stride of `encodeGaps prev pids`. -/
def pidGapsStride (prev : Nat) : List Nat → Nat
  | [] => 1
  | x :: xs => 2 ^ (2 * ilog2 ((x - prev - 1) + 1) + 1) * pidGapsStride x xs

/-- Exact affine stride of `encodePidTable pids`. -/
def pidTableStride (pids : List Nat) : Nat :=
  2 ^ (2 * ilog2 (pids.length + 1) + 1) * pidGapsStride 0 pids

/-- Exact affine stride of a `pfid` header `(pids, k, s, m - 1)`. -/
def pfidHeaderStride (pids : List Nat) (k s m1 : Nat) : Nat :=
  pidTableStride pids *
    (2 ^ (2 * ilog2 (k + 1) + 1) *
      (2 ^ (2 * ilog2 (s + 1) + 1) * 2 ^ (2 * ilog2 (m1 + 1) + 1)))

private theorem encodeGaps_affine :
    ∀ (pids : List Nat) (prev body : Nat),
      encodeGaps prev pids body = encodeGaps prev pids 0 + pidGapsStride prev pids * body
  | [], _, body => by simp [encodeGaps, pidGapsStride]
  | x :: xs, prev, body => by
      simp only [encodeGaps, pidGapsStride]
      rw [encodeGaps_affine xs x body]
      rw [gammaEncode_affine (x - prev - 1) (encodeGaps x xs 0 + pidGapsStride x xs * body)]
      rw [gammaEncode_affine (x - prev - 1) (encodeGaps x xs 0)]
      rw [Nat.mul_add, Nat.mul_assoc]
      omega

private theorem pidGapsStride_eq_pow2 :
    ∀ (pids : List Nat) (prev : Nat),
      pidGapsStride prev pids = 2 ^ pidGapsStrideExp prev pids
  | [], _ => by simp [pidGapsStride, pidGapsStrideExp]
  | x :: xs, prev => by
      simp only [pidGapsStride, pidGapsStrideExp, Nat.pow_add]
      rw [pidGapsStride_eq_pow2 xs x]

/-- **Theorem 1 (`peid_affine_slice`)**: For any fixed PID table `pids`, `encodePidTable pids body`
    is an exact affine progression in `body`: `encodePidTable pids 0 + pidTableStride pids * body`. -/
theorem peid_affine_slice (pids : List Nat) (body : Nat) :
    encodePidTable pids body = encodePidTable pids 0 + pidTableStride pids * body := by
  unfold encodePidTable pidTableStride
  rw [encodeGaps_affine pids 0 body]
  rw [gammaEncode_affine pids.length (encodeGaps 0 pids 0 + pidGapsStride 0 pids * body)]
  rw [gammaEncode_affine pids.length (encodeGaps 0 pids 0)]
  rw [Nat.mul_add, Nat.mul_assoc]
  omega

/-- **Theorem 2 (`pidTableStride_pow2`)**: Every PID-table affine stride is an exact power of two:
    `pidTableStride pids = 2 ^ pidTableStrideExp pids`. -/
theorem pidTableStride_pow2 (pids : List Nat) :
    pidTableStride pids = 2 ^ pidTableStrideExp pids := by
  unfold pidTableStride pidTableStrideExp
  rw [pidGapsStride_eq_pow2 pids 0, ← Nat.pow_add]

/-- **Theorem 3 (`pidTableStride_pos`)**: Every PID-table affine stride is strictly positive. -/
theorem pidTableStride_pos (pids : List Nat) : 0 < pidTableStride pids := by
  rw [pidTableStride_pow2]
  exact Nat.pow_pos (by omega)

private theorem gammaEncode_add_rem (v a b : Nat) :
    gammaEncode v (a + b) = gammaEncode v a + 2 ^ (2 * ilog2 (v + 1) + 1) * b := by
  rw [gammaEncode_affine v (a + b), gammaEncode_affine v a, Nat.mul_add]
  omega

/-- **Theorem 4 (`pfid_affine_slice`)**: For any fixed `pfid` header `(pids, k, s, m - 1)`,
    `encodePfidHeader pids k s m1 body` is an exact affine progression in `body` with stride
    `pfidHeaderStride pids k s m1`. -/
theorem pfid_affine_slice (pids : List Nat) (k s m1 body : Nat) :
    encodePfidHeader pids k s m1 body =
      encodePfidHeader pids k s m1 0 + pfidHeaderStride pids k s m1 * body := by
  unfold encodePfidHeader pfidHeaderStride encodeFidHeader
  rw [gammaEncode_affine m1 body, gammaEncode_add_rem s, gammaEncode_add_rem k]
  rw [peid_affine_slice pids, peid_affine_slice pids (gammaEncode k (gammaEncode s (gammaEncode m1 0)))]
  rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]
  omega

end Pimp.Peid
