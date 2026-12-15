import Pimp.Gamma

/-!
# Pimp `eid-v1` Expression Header Codec & Bijection (`Pimp.Eid`)

Machine-checked zero-`sorry`, zero-axiom proofs of the `eid-v1` node-header bijection
across all 4 regimes (`more ∈ {false, true}` × `k < 8` / `k ≥ 8` with `GAMMA = 8`),
plus the closed-form `EID (3 * c + 2) = Nat c` law and `docs/FORMAT.md` golden vectors `0..8`.
-/

namespace Pimp.Eid

open Pimp.Gamma

/-- Run-length Elias-gamma threshold for consecutive λ-abstractions (`docs/FORMAT.md`). -/
def GAMMA : Nat := 8

/-- Node head constructor (after stripping `k` leading λ-abstractions). -/
inductive HeadKind where
  | var (v : Nat)
  | app
  | nat (c : Nat)
  deriving DecidableEq, Repr

/-- Validity invariant for a decoded/encoded node header at binder depth `d` with hole flag `more`:
    - `var v` requires `v < d + k` (valid De Bruijn level);
    - terminal leaves (`more = false` with `var` or `nat`) carry remainder `acc = 0`. -/
def ValidHead (k : Nat) (kind : HeadKind) (d : Nat) (more : Bool) (acc : Nat) : Prop :=
  match kind with
  | .var v => v < d + k ∧ (more = false → acc = 0)
  | .app   => True
  | .nat _ => more = false → acc = 0

/-- Decode payload after `GAMMA` prefix λs and the gamma-encoded extra λ count have been consumed. -/
def decodePackedPayload (h D : Nat) (more : Bool) : HeadKind × Nat :=
  if more then
    let q := h / (D + 2)
    let r := h % (D + 2)
    if r < D then (.var r, q)
    else if r = D then (.app, q)
    else
      let (c, h2) := gammaDecode q
      (.nat c, h2)
  else
    if h < D then (.var h, 0)
    else
      let q := (h - D) / 2
      let r := (h - D) % 2
      if r = 0 then (.app, q)
      else (.nat q, 0)

/-- Parametric prefix-loop header decoder consuming up to `steps` prefix λs before gamma packing. -/
def decodeHeadAux : Nat → Nat → Nat → Nat → Bool → Nat × HeadKind × Nat
  | 0, k, n, d, more =>
      let (extra, h) := gammaDecode n
      let kTotal := k + extra
      let D := d + extra
      let (kind, rem) := decodePackedPayload h D more
      (kTotal, kind, rem)
  | steps + 1, k, n, d, more =>
      if more then
        let q := n / (d + 3)
        let r := n % (d + 3)
        if r < d then (k, .var r, q)
        else if r = d then decodeHeadAux steps (k + 1) q (d + 1) true
        else if r = d + 1 then (k, .app, q)
        else
          let (c, h) := gammaDecode q
          (k, .nat c, h)
      else
        if n < d then (k, .var n, 0)
        else
          let q := (n - d) / 3
          let r := (n - d) % 3
          if r = 0 then decodeHeadAux steps (k + 1) q (d + 1) false
          else if r = 1 then (k, .app, q)
          else (k, .nat q, 0)

/-- Full `eid-v1` node header decoder covering all 4 regimes (`more ∈ {false, true}` × `k < 8` / `k ≥ 8`). -/
def decodeHead (n d : Nat) (more : Bool) : Nat × HeadKind × Nat :=
  decodeHeadAux GAMMA 0 n d more

/-- Encode payload at final depth `D = d + k` in packed (`k ≥ GAMMA`) or unpacked (`k < GAMMA`) mode. -/
def encodePayload (kind : HeadKind) (D : Nat) (packed more : Bool) (acc : Nat) : Nat :=
  if more then
    let base := if packed then D + 2 else D + 3
    match kind with
    | .var v => base * acc + v
    | .app   => base * acc + (if packed then D else D + 1)
    | .nat c => base * (gammaEncode c acc) + (if packed then D + 1 else D + 2)
  else
    match kind with
    | .var v => v
    | .app   => if packed then D + 2 * acc else D + 3 * acc + 1
    | .nat c => if packed then D + 2 * c + 1 else D + 3 * c + 2

/-- Wrap `steps` prefix λ steps from `d + steps - 1` down to `d`. -/
def wrapLams : Nat → Nat → Bool → Nat → Nat
  | 0, _, _, acc => acc
  | steps + 1, d, more, acc =>
      let inner := wrapLams steps (d + 1) more acc
      if more then (d + 3) * inner + d else 3 * inner + d

/-- Parametric header encoder with gamma threshold `thresh`. -/
def encodeHeadWith (thresh k : Nat) (kind : HeadKind) (d : Nat) (more : Bool) (acc : Nat) : Nat :=
  let D := d + k
  let packed := decide (thresh ≤ k)
  let payload := encodePayload kind D packed more acc
  let afterGamma := if packed then gammaEncode (k - thresh) payload else payload
  wrapLams (min k thresh) d more afterGamma

/-- Full `eid-v1` node header encoder covering all 4 regimes (`more ∈ {false, true}` × `k < 8` / `k ≥ 8`). -/
def encodeHead (k : Nat) (kind : HeadKind) (d : Nat) (more : Bool) (acc : Nat) : Nat :=
  encodeHeadWith GAMMA k kind d more acc

private theorem mul_add_div_exact {b q r : Nat} (hr : r < b) :
    (b * q + r) / b = q := by
  have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le r) hr
  rw [Nat.mul_add_div hb, Nat.div_eq_of_lt hr, Nat.add_zero]

private theorem mul_add_mod_exact {b q r : Nat} (hr : r < b) :
    (b * q + r) % b = r := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

private theorem decodeHeadAux_shift :
    ∀ (steps k1 k2 n d : Nat) (more : Bool),
      decodeHeadAux steps (k1 + k2) n d more =
        let (k', kind, rem) := decodeHeadAux steps k2 n d more
        (k1 + k', kind, rem)
  | 0, k1, k2, n, d, more => by
      simp only [decodeHeadAux]
      cases gammaDecode n with
      | mk extra rem =>
        simp only [Nat.add_assoc]
  | steps + 1, k1, k2, n, d, more => by
      simp only [decodeHeadAux]
      cases more with
      | true =>
        simp only [↓reduceIte]
        split
        · rfl
        · split
          · have hrec := decodeHeadAux_shift steps k1 (k2 + 1) (n / (d + 3)) (d + 1) true
            have hk : k1 + k2 + 1 = k1 + (k2 + 1) := by omega
            rw [hk, hrec]
          · split
            · rfl
            · rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        split
        · rfl
        · split
          · have hrec := decodeHeadAux_shift steps k1 (k2 + 1) ((n - d) / 3) (d + 1) false
            have hk : k1 + k2 + 1 = k1 + (k2 + 1) := by omega
            rw [hk, hrec]
          · split
            · rfl
            · rfl

private theorem decodeHeadAux_wrapLam_step (steps k d inner : Nat) (more : Bool) :
    decodeHeadAux (steps + 1) k
      (if more then (d + 3) * inner + d else 3 * inner + d) d more =
    decodeHeadAux steps (k + 1) inner (d + 1) more := by
  cases more with
  | true =>
    simp only [decodeHeadAux, ↓reduceIte]
    have hlt : d < d + 3 := by omega
    rw [mul_add_div_exact hlt, mul_add_mod_exact hlt]
    simp only [Nat.lt_irrefl, ↓reduceIte]
  | false =>
    simp only [decodeHeadAux, Bool.false_eq_true, ↓reduceIte]
    have hnotlt : ¬ (3 * inner + d < d) := by omega
    have hsub : 3 * inner + d - d = 3 * inner := by omega
    have hdiv : (3 * inner + d - d) / 3 = inner := by rw [hsub]; omega
    have hmod : (3 * inner + d - d) % 3 = 0 := by rw [hsub]; omega
    simp only [eq_false hnotlt, ↓reduceIte, hmod, hdiv]

private theorem decodeHeadAux_wrapLams :
    ∀ (m rem k d : Nat) (more : Bool) (acc : Nat),
      decodeHeadAux (m + rem) k (wrapLams m d more acc) d more =
        decodeHeadAux rem (k + m) acc (d + m) more
  | 0, rem, k, d, more, acc => by
      simp [wrapLams]
  | m + 1, rem, k, d, more, acc => by
      have hstep : m + 1 + rem = (m + rem) + 1 := by omega
      rw [hstep, wrapLams]
      rw [decodeHeadAux_wrapLam_step]
      rw [decodeHeadAux_wrapLams m rem (k + 1) (d + 1) more acc]
      have hk : k + 1 + m = k + (m + 1) := by omega
      have hd : d + 1 + m = d + (m + 1) := by omega
      rw [hk, hd]

private theorem decodePackedPayload_encodePayload
    (kind : HeadKind) (D : Nat) (more : Bool) (acc : Nat)
    (hv : match kind with
          | .var v => v < D ∧ (more = false → acc = 0)
          | .app   => True
          | .nat _ => more = false → acc = 0) :
    decodePackedPayload (encodePayload kind D true more acc) D more = (kind, acc) := by
  cases more with
  | true =>
    cases kind with
    | var v =>
      have hlt : v < D := hv.1
      have hlt2 : v < D + 2 := by omega
      simp only [encodePayload, decodePackedPayload, ↓reduceIte]
      rw [mul_add_div_exact hlt2, mul_add_mod_exact hlt2]
      simp only [eq_true hlt, ↓reduceIte]
    | app =>
      have hlt2 : D < D + 2 := by omega
      simp only [encodePayload, decodePackedPayload, ↓reduceIte]
      rw [mul_add_div_exact hlt2, mul_add_mod_exact hlt2]
      simp only [Nat.lt_irrefl, ↓reduceIte]
    | nat c =>
      have hlt2 : D + 1 < D + 2 := by omega
      simp only [encodePayload, decodePackedPayload, ↓reduceIte]
      rw [mul_add_div_exact hlt2, mul_add_mod_exact hlt2]
      have h1 : ¬ (D + 1 < D) := by omega
      have h2 : ¬ (D + 1 = D) := by omega
      simp only [eq_false h1, eq_false h2, ↓reduceIte, gammaDecode_gammaEncode]
  | false =>
    cases kind with
    | var v =>
      have hlt : v < D := hv.1
      have hacc : acc = 0 := hv.2 rfl
      subst hacc
      simp only [encodePayload, decodePackedPayload, Bool.false_eq_true, ↓reduceIte,
        eq_true hlt]
    | app =>
      simp only [encodePayload, decodePackedPayload, Bool.false_eq_true, ↓reduceIte]
      have hnotlt : ¬ (D + 2 * acc < D) := by omega
      have hsub : D + 2 * acc - D = 2 * acc := by omega
      have hdiv : (D + 2 * acc - D) / 2 = acc := by rw [hsub]; omega
      have hmod : (D + 2 * acc - D) % 2 = 0 := by rw [hsub]; omega
      simp only [eq_false hnotlt, ↓reduceIte, hmod, hdiv]
    | nat c =>
      have hacc : acc = 0 := hv rfl
      subst hacc
      simp only [encodePayload, decodePackedPayload, Bool.false_eq_true, ↓reduceIte]
      have hnotlt : ¬ (D + 2 * c + 1 < D) := by omega
      have hsub : D + 2 * c + 1 - D = 2 * c + 1 := by omega
      have hdiv : (D + 2 * c + 1 - D) / 2 = c := by rw [hsub]; omega
      have hmod : (D + 2 * c + 1 - D) % 2 = 1 := by rw [hsub]; omega
      simp only [eq_false hnotlt, ↓reduceIte, hmod, Nat.one_ne_zero, hdiv]

private theorem decodeHeadAux_unpackedPayload
    (rem k D : Nat) (kind : HeadKind) (more : Bool) (acc : Nat)
    (hv : match kind with
          | .var v => v < D ∧ (more = false → acc = 0)
          | .app   => True
          | .nat _ => more = false → acc = 0) :
    decodeHeadAux (rem + 1) k (encodePayload kind D false more acc) D more = (k, kind, acc) := by
  cases more with
  | true =>
    cases kind with
    | var v =>
      have hlt : v < D := hv.1
      have hlt3 : v < D + 3 := by omega
      simp only [encodePayload, decodeHeadAux, ↓reduceIte, Bool.false_eq_true]
      rw [mul_add_div_exact hlt3, mul_add_mod_exact hlt3]
      simp only [eq_true hlt, ↓reduceIte]
    | app =>
      have hlt3 : D + 1 < D + 3 := by omega
      simp only [encodePayload, decodeHeadAux, ↓reduceIte, Bool.false_eq_true]
      rw [mul_add_div_exact hlt3, mul_add_mod_exact hlt3]
      have h1 : ¬ (D + 1 < D) := by omega
      have h2 : ¬ (D + 1 = D) := by omega
      simp only [eq_false h1, eq_false h2, ↓reduceIte]
    | nat c =>
      have hlt3 : D + 2 < D + 3 := by omega
      simp only [encodePayload, decodeHeadAux, ↓reduceIte, Bool.false_eq_true]
      rw [mul_add_div_exact hlt3, mul_add_mod_exact hlt3]
      have h1 : ¬ (D + 2 < D) := by omega
      have h2 : ¬ (D + 2 = D) := by omega
      have h3 : ¬ (D + 2 = D + 1) := by omega
      simp only [eq_false h1, eq_false h2, eq_false h3, ↓reduceIte, gammaDecode_gammaEncode]
  | false =>
    cases kind with
    | var v =>
      have hlt : v < D := hv.1
      have hacc : acc = 0 := hv.2 rfl
      subst hacc
      simp only [encodePayload, decodeHeadAux, Bool.false_eq_true, ↓reduceIte, eq_true hlt]
    | app =>
      simp only [encodePayload, decodeHeadAux, Bool.false_eq_true, ↓reduceIte]
      have hnotlt : ¬ (D + 3 * acc + 1 < D) := by omega
      have hsub : D + 3 * acc + 1 - D = 3 * acc + 1 := by omega
      have hdiv : (D + 3 * acc + 1 - D) / 3 = acc := by rw [hsub]; omega
      have hmod : (D + 3 * acc + 1 - D) % 3 = 1 := by rw [hsub]; omega
      simp only [eq_false hnotlt, ↓reduceIte, hmod, Nat.one_ne_zero, hdiv]
    | nat c =>
      have hacc : acc = 0 := hv rfl
      subst hacc
      simp only [encodePayload, decodeHeadAux, Bool.false_eq_true, ↓reduceIte]
      have hnotlt : ¬ (D + 3 * c + 2 < D) := by omega
      have hsub : D + 3 * c + 2 - D = 3 * c + 2 := by omega
      have hdiv : (D + 3 * c + 2 - D) / 3 = c := by rw [hsub]; omega
      have hmod : (D + 3 * c + 2 - D) % 3 = 2 := by rw [hsub]; omega
      have h20 : ¬ (2 = 0) := by omega
      have h21 : ¬ (2 = 1) := by omega
      simp only [eq_false hnotlt, ↓reduceIte, hmod, eq_false h20, eq_false h21, hdiv]

/-- Full general head left-inverse across ALL 4 regimes (`more ∈ {false, true}` × `k < 8` / `k ≥ 8`). -/
theorem decodeHead_encodeHead (k : Nat) (kind : HeadKind) (d : Nat) (more : Bool) (acc : Nat)
    (hvalid : ValidHead k kind d more acc) :
    decodeHead (encodeHead k kind d more acc) d more = (k, kind, acc) := by
  unfold decodeHead encodeHead encodeHeadWith
  dsimp only
  by_cases hpacked : GAMMA ≤ k
  · have hmin : min k GAMMA = GAMMA := Nat.min_eq_right hpacked
    simp only [decide_eq_true hpacked, ↓reduceIte, hmin]
    have hwrap := decodeHeadAux_wrapLams GAMMA 0 0 d more
      (gammaEncode (k - GAMMA) (encodePayload kind (d + k) true more acc))
    simp only [Nat.add_zero, Nat.zero_add] at hwrap
    rw [hwrap]
    simp only [decodeHeadAux, gammaDecode_gammaEncode]
    have hk : GAMMA + (k - GAMMA) = k := by omega
    have hD : d + GAMMA + (k - GAMMA) = d + k := by omega
    rw [hk, hD]
    rw [decodePackedPayload_encodePayload kind (d + k) more acc hvalid]
  · have hlt : k < GAMMA := by omega
    have hmin : min k GAMMA = k := Nat.min_eq_left (by omega)
    simp only [decide_eq_false hpacked, Bool.false_eq_true, ↓reduceIte, hmin]
    have hsplit : k + ((GAMMA - 1 - k) + 1) = GAMMA := by omega
    have hwrap := decodeHeadAux_wrapLams k ((GAMMA - 1 - k) + 1) 0 d more
      (encodePayload kind (d + k) false more acc)
    rw [hsplit, Nat.zero_add] at hwrap
    rw [hwrap]
    exact decodeHeadAux_unpackedPayload (GAMMA - 1 - k) k (d + k) kind more acc hvalid

private theorem encodePayload_decodePackedPayload (h D : Nat) (more : Bool) :
    let (kind, acc) := decodePackedPayload h D more
    (match kind with
     | .var v => v < D ∧ (more = false → acc = 0)
     | .app   => True
     | .nat _ => more = false → acc = 0) ∧
    encodePayload kind D true more acc = h := by
  cases more with
  | true =>
    simp only [decodePackedPayload, ↓reduceIte]
    have hpos : 0 < D + 2 := by omega
    have hmod_lt : h % (D + 2) < D + 2 := Nat.mod_lt h hpos
    have hdm : (D + 2) * (h / (D + 2)) + h % (D + 2) = h := Nat.div_add_mod h (D + 2)
    by_cases h1 : h % (D + 2) < D
    · simp only [eq_true h1, ↓reduceIte]
      refine ⟨⟨trivial, fun hf => Bool.noConfusion hf⟩, ?_⟩
      simp only [encodePayload, ↓reduceIte]
      exact hdm
    · simp only [eq_false h1, ↓reduceIte]
      by_cases h2 : h % (D + 2) = D
      · simp only [eq_true h2, ↓reduceIte]
        refine ⟨trivial, ?_⟩
        simp only [encodePayload, ↓reduceIte]
        omega
      · simp only [eq_false h2, ↓reduceIte]
        have h3 : h % (D + 2) = D + 1 := by omega
        have hgam := gammaEncode_gammaDecode (h / (D + 2))
        cases hg : gammaDecode (h / (D + 2)) with
        | mk c h2' =>
          rw [hg] at hgam
          dsimp only at hgam ⊢
          refine ⟨fun hf => Bool.noConfusion hf, ?_⟩
          simp only [encodePayload, ↓reduceIte, hgam]
          omega
  | false =>
    simp only [decodePackedPayload, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : h < D
    · simp only [eq_true h1, ↓reduceIte]
      exact ⟨⟨trivial, fun _ => trivial⟩, rfl⟩
    · simp only [eq_false h1, ↓reduceIte]
      by_cases h2 : (h - D) % 2 = 0
      · simp only [eq_true h2, ↓reduceIte]
        refine ⟨trivial, ?_⟩
        simp only [encodePayload, Bool.false_eq_true, ↓reduceIte]
        omega
      · simp only [eq_false h2, ↓reduceIte]
        have h3 : (h - D) % 2 = 1 := by omega
        refine ⟨fun _ => trivial, ?_⟩
        simp only [encodePayload, Bool.false_eq_true, ↓reduceIte]
        omega

private theorem encodeHeadWith_zero_k (steps : Nat) (kind : HeadKind) (d : Nat) (more : Bool) (acc : Nat) :
    encodeHeadWith (steps + 1) 0 kind d more acc = encodePayload kind d false more acc := by
  unfold encodeHeadWith
  have hnot : ¬ (steps + 1 ≤ 0) := by omega
  have hmin : min 0 (steps + 1) = 0 := by omega
  simp only [Nat.add_zero, decide_eq_false hnot, Bool.false_eq_true, ↓reduceIte, hmin, wrapLams]

private theorem encodeHeadWith_decodeHeadAux :
    ∀ (steps n d : Nat) (more : Bool),
      let (k, kind, acc) := decodeHeadAux steps 0 n d more
      ValidHead k kind d more acc ∧ encodeHeadWith steps k kind d more acc = n
  | 0, n, d, more => by
      simp only [decodeHeadAux, Nat.zero_add]
      have hgam := gammaEncode_gammaDecode n
      cases hg : gammaDecode n with
      | mk extra h =>
        rw [hg] at hgam
        dsimp only at hgam ⊢
        have hp := encodePayload_decodePackedPayload h (d + extra) more
        cases hdp : decodePackedPayload h (d + extra) more with
        | mk kind acc =>
          rw [hdp] at hp
          dsimp only at hp ⊢
          refine ⟨hp.1, ?_⟩
          unfold encodeHeadWith
          simp only [Nat.zero_le, decide_true, ↓reduceIte, Nat.sub_zero, Nat.min_zero, wrapLams]
          rw [hp.2, hgam]
  | steps + 1, n, d, more => by
      cases more with
      | true =>
        simp only [decodeHeadAux, ↓reduceIte]
        have hpos : 0 < d + 3 := by omega
        have hmod_lt : n % (d + 3) < d + 3 := Nat.mod_lt n hpos
        have hdm : (d + 3) * (n / (d + 3)) + n % (d + 3) = n := Nat.div_add_mod n (d + 3)
        by_cases h1 : n % (d + 3) < d
        · simp only [eq_true h1, ↓reduceIte]
          refine ⟨⟨by omega, fun hf => Bool.noConfusion hf⟩, ?_⟩
          rw [encodeHeadWith_zero_k]
          simp only [encodePayload, Bool.false_eq_true, ↓reduceIte]
          exact hdm
        · simp only [eq_false h1, ↓reduceIte]
          by_cases h2 : n % (d + 3) = d
          · simp only [eq_true h2, ↓reduceIte]
            have hshift := decodeHeadAux_shift steps 1 0 (n / (d + 3)) (d + 1) true
            simp only [Nat.add_zero] at hshift
            rw [hshift]
            have ih := encodeHeadWith_decodeHeadAux steps (n / (d + 3)) (d + 1) true
            cases hd' : decodeHeadAux steps 0 (n / (d + 3)) (d + 1) true with
            | mk dk rest =>
              cases rest with
              | mk kind acc =>
                rw [hd'] at ih
                dsimp only at ih ⊢
                have hvalid' : ValidHead (1 + dk) kind d true acc := by
                  have hD : d + (1 + dk) = d + 1 + dk := by omega
                  cases kind with
                  | var v =>
                    have hv := ih.1
                    dsimp only [ValidHead] at hv ⊢
                    rw [hD]; exact hv
                  | app => trivial
                  | nat c => exact ih.1
                refine ⟨hvalid', ?_⟩
                unfold encodeHeadWith at ih ⊢
                have hmin : min (1 + dk) (steps + 1) = min dk steps + 1 := by omega
                have hle : decide (steps + 1 ≤ 1 + dk) = decide (steps ≤ dk) := by
                  by_cases h : steps ≤ dk
                  · have h' : steps + 1 ≤ 1 + dk := by omega
                    simp [h, h']
                  · have h' : ¬ (steps + 1 ≤ 1 + dk) := by omega
                    simp [h, h']
                have hsub : 1 + dk - (steps + 1) = dk - steps := by omega
                have hD : d + (1 + dk) = d + 1 + dk := by omega
                dsimp only at ih ⊢
                rw [hmin, wrapLams, hle, hsub, hD]
                simp only [↓reduceIte]
                rw [ih.2]
                omega
          · simp only [eq_false h2, ↓reduceIte]
            by_cases h3 : n % (d + 3) = d + 1
            · simp only [eq_true h3, ↓reduceIte]
              refine ⟨trivial, ?_⟩
              rw [encodeHeadWith_zero_k]
              simp only [encodePayload, Bool.false_eq_true, ↓reduceIte]
              omega
            · simp only [eq_false h3, ↓reduceIte]
              have h4 : n % (d + 3) = d + 2 := by omega
              have hgam := gammaEncode_gammaDecode (n / (d + 3))
              cases hg : gammaDecode (n / (d + 3)) with
              | mk c h' =>
                rw [hg] at hgam
                dsimp only at hgam ⊢
                refine ⟨fun hf => Bool.noConfusion hf, ?_⟩
                rw [encodeHeadWith_zero_k]
                simp only [encodePayload, Bool.false_eq_true, ↓reduceIte, hgam]
                omega
      | false =>
        simp only [decodeHeadAux, Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : n < d
        · simp only [eq_true h1, ↓reduceIte]
          refine ⟨⟨by omega, fun _ => rfl⟩, ?_⟩
          rw [encodeHeadWith_zero_k]
          simp only [encodePayload, Bool.false_eq_true, ↓reduceIte]
        · simp only [eq_false h1, ↓reduceIte]
          by_cases h2 : (n - d) % 3 = 0
          · simp only [eq_true h2, ↓reduceIte]
            have hshift := decodeHeadAux_shift steps 1 0 ((n - d) / 3) (d + 1) false
            simp only [Nat.add_zero] at hshift
            rw [hshift]
            have ih := encodeHeadWith_decodeHeadAux steps ((n - d) / 3) (d + 1) false
            cases hd' : decodeHeadAux steps 0 ((n - d) / 3) (d + 1) false with
            | mk dk rest =>
              cases rest with
              | mk kind acc =>
                rw [hd'] at ih
                dsimp only at ih ⊢
                have hvalid' : ValidHead (1 + dk) kind d false acc := by
                  have hD : d + (1 + dk) = d + 1 + dk := by omega
                  cases kind with
                  | var v =>
                    have hv := ih.1
                    dsimp only [ValidHead] at hv ⊢
                    rw [hD]; exact hv
                  | app => trivial
                  | nat c => exact ih.1
                refine ⟨hvalid', ?_⟩
                unfold encodeHeadWith at ih ⊢
                have hmin : min (1 + dk) (steps + 1) = min dk steps + 1 := by omega
                have hle : decide (steps + 1 ≤ 1 + dk) = decide (steps ≤ dk) := by
                  by_cases h : steps ≤ dk
                  · have h' : steps + 1 ≤ 1 + dk := by omega
                    simp [h, h']
                  · have h' : ¬ (steps + 1 ≤ 1 + dk) := by omega
                    simp [h, h']
                have hsub : 1 + dk - (steps + 1) = dk - steps := by omega
                have hD : d + (1 + dk) = d + 1 + dk := by omega
                dsimp only at ih ⊢
                rw [hmin, wrapLams, hle, hsub, hD]
                simp only [Bool.false_eq_true, ↓reduceIte]
                rw [ih.2]
                omega
          · simp only [eq_false h2, ↓reduceIte]
            by_cases h3 : (n - d) % 3 = 1
            · simp only [eq_true h3, ↓reduceIte]
              refine ⟨trivial, ?_⟩
              rw [encodeHeadWith_zero_k]
              simp only [encodePayload, Bool.false_eq_true, ↓reduceIte]
              omega
            · simp only [eq_false h3, ↓reduceIte]
              have h4 : (n - d) % 3 = 2 := by omega
              refine ⟨fun _ => rfl, ?_⟩
              rw [encodeHeadWith_zero_k]
              simp only [encodePayload, Bool.false_eq_true, ↓reduceIte]
              omega

/-- Decoded headers always satisfy `ValidHead`. -/
theorem decodeHead_valid (n d : Nat) (more : Bool) :
    let (k, kind, acc) := decodeHead n d more
    ValidHead k kind d more acc :=
  (encodeHeadWith_decodeHeadAux GAMMA n d more).1

/-- Full general head right-inverse across ALL 4 regimes (`more ∈ {false, true}` × `k < 8` / `k ≥ 8`). -/
theorem encodeHead_decodeHead (n d : Nat) (more : Bool) :
    let (k, kind, acc) := decodeHead n d more
    encodeHead k kind d more acc = n :=
  (encodeHeadWith_decodeHeadAux GAMMA n d more).2

/-- Closed-form arithmetic law at root (`d = 0`, terminal): `EID (3 * c + 2)` always selects `Nat(c)`. -/
theorem eid_nat_closed_form (c : Nat) :
    (3 * c + 2) / 3 = c ∧ (3 * c + 2) % 3 = 2 := by
  omega

/-- Closed-form header decode at root (`d = 0`, terminal): `decodeHead (3 * c + 2) 0 false = (0, .nat c, 0)`. -/
theorem decodeHead_nat_closed_form (c : Nat) :
    decodeHead (3 * c + 2) 0 false = (0, .nat c, 0) := by
  have h := decodeHead_encodeHead 0 (.nat c) 0 false 0 (fun _ => rfl)
  simpa [encodeHead, encodeHeadWith, encodePayload, wrapLams, GAMMA] using h

/-- Bounded hole-stack preorder node decoder for verifying `docs/FORMAT.md` golden vectors. -/
def decodePreorderFuel : Nat → List Nat → Nat → List (Nat × HeadKind)
  | 0, _, _ => []
  | _, [], _ => []
  | fuel + 1, d :: rest, n =>
      let more := !rest.isEmpty
      let (k, kind, n') := decodeHead n d more
      match kind with
      | .app =>
          let D := d + k
          (k, .app) :: decodePreorderFuel fuel (D :: D :: rest) n'
      | _ =>
          (k, kind) :: decodePreorderFuel fuel rest n'

/-- Decode a closed `eid-v1` expression (`context = 0`) into its preorder node list. -/
def decodeEidPreorder (n : Nat) : List (Nat × HeadKind) :=
  decodePreorderFuel (n + 16) [0] n

private theorem gammaDecode_zero : gammaDecode 0 = (0, 0) :=
  gammaDecode_even 0

/-- Golden vector `EID 0`: `[Var(k=1, v=0)]` (`λx. x`). -/
theorem golden_eid_0 : decodeEidPreorder 0 = [(1, .var 0)] := by decide

/-- Golden vector `EID 1`: `[App(0), Var(1, 0), Var(1, 0)]` (`I I`). -/
theorem golden_eid_1 : decodeEidPreorder 1 = [(0, .app), (1, .var 0), (1, .var 0)] := by decide

/-- Golden vector `EID 2`: `[Nat(0, 0)]` (`0`). -/
theorem golden_eid_2 : decodeEidPreorder 2 = [(0, .nat 0)] := by decide

/-- Golden vector `EID 3`: `[Var(2, 0)]` (`λx. λy. x`). -/
theorem golden_eid_3 : decodeEidPreorder 3 = [(2, .var 0)] := by decide

/-- Golden vector `EID 4`: `[App(0), App(0), Var(1, 0), Var(1, 0), Var(1, 0)]` (`(I I) I`). -/
theorem golden_eid_4 :
    decodeEidPreorder 4 = [(0, .app), (0, .app), (1, .var 0), (1, .var 0), (1, .var 0)] := by
  decide

/-- Golden vector `EID 5`: `[Nat(0, 1)]` (`1`). -/
theorem golden_eid_5 : decodeEidPreorder 5 = [(0, .nat 1)] := by decide

/-- Golden vector `EID 6`: `[App(1), Var(0, 0), Var(0, 0)]` (`λx. x x`). -/
theorem golden_eid_6 : decodeEidPreorder 6 = [(1, .app), (0, .var 0), (0, .var 0)] := by decide

/-- Golden vector `EID 7`: `[App(0), Nat(0, 0), Var(1, 0)]` (`0 I`). -/
theorem golden_eid_7 : decodeEidPreorder 7 = [(0, .app), (0, .nat 0), (1, .var 0)] := by
  simp [decodeEidPreorder, decodePreorderFuel, decodeHead, decodeHeadAux, GAMMA, gammaDecode_zero]

/-- Golden vector `EID 8`: `[Nat(0, 2)]` (`2`). -/
theorem golden_eid_8 : decodeEidPreorder 8 = [(0, .nat 2)] := by decide

end Pimp.Eid
