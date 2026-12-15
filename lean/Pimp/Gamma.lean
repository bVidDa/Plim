/-!
# Pimp Prefix-Free Elias-Gamma Bijection (`Pimp.Gamma`)

Machine-checked zero-`sorry`, zero-axiom proofs of the exact Elias-gamma
bijection `ℕ ↔ ℕ × ℕ` specified in `docs/FORMAT.md`:
- `gammaDecode_gammaEncode (v r : Nat) : gammaDecode (gammaEncode v r) = (v, r)`
- `gammaEncode_gammaDecode (n : Nat) : let (v, r) := gammaDecode n; gammaEncode v r = n`
- `gammaEncode_affine (v r : Nat) : gammaEncode v r = gammaEncode v 0 + 2 ^ (2 * ilog2 (v + 1) + 1) * r`
- `gammaEncode_zero (r : Nat) : gammaEncode 0 r = 2 * r`
- `gammaDecode_even (r : Nat) : gammaDecode (2 * r) = (0, r)`
-/

namespace Pimp.Gamma

/-- Count trailing zero bits of a positive natural number (`v_2(p)`). Returns `0` for `p = 0`. -/
def trailingZeros (p : Nat) : Nat :=
  if p = 0 then 0
  else if p % 2 = 0 then 1 + trailingZeros (p / 2)
  else 0
termination_by p

/-- Floor of base-2 logarithm (`floor(log2(n))` for `n >= 1`, `0` for `n <= 1`). -/
def ilog2 (n : Nat) : Nat :=
  if n ≤ 1 then 0
  else 1 + ilog2 (n / 2)
termination_by n

/-- Exact prefix-free Elias-gamma decode: `ℕ → ℕ × ℕ`. -/
def gammaDecode (n : Nat) : Nat × Nat :=
  let p := n + 1
  let z := trailingZeros p
  let powZ := 2 ^ z
  let shifted := p / (2 ^ (z + 1))
  let t := shifted % powZ
  let val := (powZ - 1) + t
  let rem := shifted / powZ
  (val, rem)

/-- Exact prefix-free Elias-gamma encode: `ℕ × ℕ → ℕ`. -/
def gammaEncode (val rem : Nat) : Nat :=
  let block := val + 1
  let z := ilog2 block
  let powZ := 2 ^ z
  let t := block - powZ
  let p := powZ + t * (2 ^ (z + 1)) + rem * (2 ^ (2 * z + 1))
  p - 1

private theorem pow2_pos (k : Nat) : 0 < 2 ^ k :=
  Nat.pow_pos (by omega : 0 < 2)

private theorem trailingZeros_odd (p : Nat) (h : p % 2 = 1) : trailingZeros p = 0 := by
  unfold trailingZeros
  have hne : p ≠ 0 := by omega
  have hne2 : ¬ (p % 2 = 0) := by omega
  simp [hne, hne2]

private theorem trailingZeros_even (p : Nat) (hpos : 0 < p) (heven : p % 2 = 0) :
    trailingZeros p = 1 + trailingZeros (p / 2) := by
  rw [trailingZeros]
  have hne : p ≠ 0 := by omega
  simp [hne, heven]

private theorem trailingZeros_pow2_mul_odd (z m : Nat) :
    trailingZeros (2 ^ z * (2 * m + 1)) = z := by
  induction z with
  | zero =>
    simp only [Nat.pow_zero, Nat.one_mul]
    exact trailingZeros_odd (2 * m + 1) (by omega)
  | succ z ih =>
    have hmul : 2 ^ (z + 1) * (2 * m + 1) = 2 * (2 ^ z * (2 * m + 1)) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ z) 2, Nat.mul_assoc]
    have hpos : 0 < 2 ^ (z + 1) * (2 * m + 1) := by
      have hp := pow2_pos (z + 1)
      exact Nat.mul_pos hp (by omega)
    have heven : (2 ^ (z + 1) * (2 * m + 1)) % 2 = 0 := by
      rw [hmul]; omega
    rw [trailingZeros_even _ hpos heven]
    have hdiv : 2 ^ (z + 1) * (2 * m + 1) / 2 = 2 ^ z * (2 * m + 1) := by
      rw [hmul]; omega
    rw [hdiv, ih]
    omega

private theorem pos_decomp_trailingZeros :
    ∀ p : Nat, 0 < p →
      p = 2 ^ trailingZeros p * (2 * (p / 2 ^ (trailingZeros p + 1)) + 1) := by
  intro p
  induction p using Nat.strongRecOn with
  | ind p ih =>
    intro hpos
    by_cases heven : p % 2 = 0
    · have hhalf_pos : 0 < p / 2 := by omega
      have hhalf_lt : p / 2 < p := by omega
      have htz := trailingZeros_even p hpos heven
      have hrec := ih (p / 2) hhalf_lt hhalf_pos
      let z' := trailingZeros (p / 2)
      have hdiv_eq : p / 2 ^ (1 + z' + 1) = (p / 2) / 2 ^ (z' + 1) := by
        have hpow : 2 ^ (1 + z' + 1) = 2 * 2 ^ (z' + 1) := by
          have : 1 + z' + 1 = (z' + 1) + 1 := by omega
          rw [this, Nat.pow_succ, Nat.mul_comm]
        rw [hpow, Nat.div_div_eq_div_mul]
      rw [htz]
      change p = 2 ^ (1 + z') * (2 * (p / 2 ^ (1 + z' + 1)) + 1)
      rw [hdiv_eq]
      have hpow1 : 2 ^ (1 + z') = 2 * 2 ^ z' := by
        have : 1 + z' = z' + 1 := by omega
        rw [this, Nat.pow_succ, Nat.mul_comm]
      rw [hpow1, Nat.mul_assoc, ← hrec]
      omega
    · have hodd : p % 2 = 1 := by omega
      rw [trailingZeros_odd p hodd]
      simp only [Nat.pow_zero, Nat.one_mul, Nat.zero_add, Nat.pow_one]
      omega

private theorem ilog2_bounds :
    ∀ n : Nat, 0 < n → 2 ^ ilog2 n ≤ n ∧ n < 2 ^ (ilog2 n + 1) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hpos
    by_cases hle : n ≤ 1
    · have hn : n = 1 := by omega
      subst hn
      rw [ilog2]
      simp
    · have hgt : 1 < n := by omega
      have hhalf_pos : 0 < n / 2 := by omega
      have hhalf_lt : n / 2 < n := by omega
      have hrec := ih (n / 2) hhalf_lt hhalf_pos
      have hstep : ilog2 n = 1 + ilog2 (n / 2) := by
        rw [ilog2]
        simp [hle]
      rw [hstep]
      have hpow1 : 2 ^ (1 + ilog2 (n / 2)) = 2 * 2 ^ ilog2 (n / 2) := by
        have : 1 + ilog2 (n / 2) = ilog2 (n / 2) + 1 := by omega
        rw [this, Nat.pow_succ, Nat.mul_comm]
      have hpow2 : 2 ^ (1 + ilog2 (n / 2) + 1) = 2 * 2 ^ (ilog2 (n / 2) + 1) := by
        have : 1 + ilog2 (n / 2) + 1 = (ilog2 (n / 2) + 1) + 1 := by omega
        rw [this, Nat.pow_succ, Nat.mul_comm]
      rw [hpow1, hpow2]
      omega

private theorem ilog2_unique (n z : Nat) (hlo : 2 ^ z ≤ n) (hhi : n < 2 ^ (z + 1)) :
    ilog2 n = z := by
  have hpos : 0 < n := Nat.lt_of_lt_of_le (pow2_pos z) hlo
  have ⟨hlo', hhi'⟩ := ilog2_bounds n hpos
  by_cases hlt : ilog2 n < z
  · have hle : ilog2 n + 1 ≤ z := by omega
    have hpow : 2 ^ (ilog2 n + 1) ≤ 2 ^ z := Nat.pow_le_pow_right (by omega) hle
    omega
  · by_cases hgt : z < ilog2 n
    · have hle : z + 1 ≤ ilog2 n := by omega
      have hpow : 2 ^ (z + 1) ≤ 2 ^ ilog2 n := Nat.pow_le_pow_right (by omega) hle
      omega
    · omega

private theorem pow2_two_mul_succ (z : Nat) :
    2 ^ (2 * z + 1) = 2 ^ (z + 1) * 2 ^ z := by
  have h : 2 * z + 1 = (z + 1) + z := by omega
  rw [h, Nat.pow_add]

private theorem gamma_p_factor (z t rem : Nat) :
    2 ^ z + t * 2 ^ (z + 1) + rem * 2 ^ (2 * z + 1) =
      2 ^ z * (2 * (t + rem * 2 ^ z) + 1) := by
  have h1 : 2 ^ (z + 1) = 2 ^ z * 2 := Nat.pow_succ 2 z
  have h2 : 2 ^ (2 * z + 1) = 2 ^ z * 2 * 2 ^ z := by
    rw [pow2_two_mul_succ, h1]
  rw [h1, h2]
  have ha : t * (2 ^ z * 2) = 2 ^ z * (2 * t) := by
    rw [Nat.mul_left_comm, Nat.mul_comm t 2]
  have hb : rem * (2 ^ z * 2 * 2 ^ z) = 2 ^ z * (2 * (rem * 2 ^ z)) := by
    calc
      rem * (2 ^ z * 2 * 2 ^ z)
          = 2 ^ z * (rem * (2 * 2 ^ z)) := by
              rw [Nat.mul_assoc (2 ^ z) 2 (2 ^ z), Nat.mul_left_comm]
      _   = 2 ^ z * (2 * (rem * 2 ^ z)) := by
              rw [Nat.mul_left_comm rem 2 (2 ^ z)]
  rw [ha, hb, Nat.mul_add 2, Nat.mul_add, Nat.mul_add, Nat.mul_one]
  omega

/-- Full general left-inverse: `gammaDecode (gammaEncode v r) = (v, r)` for all `v, r : Nat`. -/
theorem gammaDecode_gammaEncode (v r : Nat) :
    gammaDecode (gammaEncode v r) = (v, r) := by
  unfold gammaDecode gammaEncode
  dsimp only
  generalize hz : ilog2 (v + 1) = z
  have hbounds := ilog2_bounds (v + 1) (by omega)
  rw [hz] at hbounds
  have hlo : 2 ^ z ≤ v + 1 := hbounds.1
  have hhi : v + 1 < 2 ^ (z + 1) := hbounds.2
  have hpowZ_pos : 0 < 2 ^ z := pow2_pos z
  have hpowZ1 : 2 ^ (z + 1) = 2 * 2 ^ z := by rw [Nat.pow_succ, Nat.mul_comm]
  generalize ht : v + 1 - 2 ^ z = t
  have ht_lt : t < 2 ^ z := by omega
  generalize hp : 2 ^ z + t * 2 ^ (z + 1) + r * 2 ^ (2 * z + 1) = p
  have hp_pos : 0 < p := by omega
  have hp_succ : p - 1 + 1 = p := by omega
  have hp_fac : p = 2 ^ z * (2 * (t + r * 2 ^ z) + 1) := by
    rw [← hp]; exact gamma_p_factor z t r
  have htz : trailingZeros (p - 1 + 1) = z := by
    rw [hp_succ, hp_fac]
    exact trailingZeros_pow2_mul_odd z (t + r * 2 ^ z)
  rw [htz]
  have hp_div : (p - 1 + 1) / 2 ^ (z + 1) = t + r * 2 ^ z := by
    rw [hp_succ]
    have hp_rw : p = 2 ^ z + 2 ^ (z + 1) * (t + r * 2 ^ z) := by
      have h1 : t * 2 ^ (z + 1) = 2 ^ (z + 1) * t := Nat.mul_comm _ _
      have h2 : r * (2 ^ (z + 1) * 2 ^ z) = 2 ^ (z + 1) * (r * 2 ^ z) := by
        rw [Nat.mul_left_comm]
      have h3 : p = 2 ^ z + (t * 2 ^ (z + 1) + r * (2 ^ (z + 1) * 2 ^ z)) := by
        rw [← hp, pow2_two_mul_succ]
        omega
      rw [h3, h1, h2, ← Nat.mul_add]
    rw [hp_rw, Nat.add_mul_div_left _ _ (pow2_pos (z + 1))]
    have hlt : 2 ^ z < 2 ^ (z + 1) := by omega
    rw [Nat.div_eq_of_lt hlt, Nat.zero_add]
  rw [hp_div]
  have hmod : (t + r * 2 ^ z) % 2 ^ z = t := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht_lt]
  have hdiv : (t + r * 2 ^ z) / 2 ^ z = r := by
    rw [Nat.add_mul_div_right _ _ hpowZ_pos, Nat.div_eq_of_lt ht_lt, Nat.zero_add]
  rw [hmod, hdiv]
  have hval : 2 ^ z - 1 + t = v := by omega
  rw [hval]

/-- Full general right-inverse: `gammaEncode v r = n` where `(v, r) = gammaDecode n`, for all `n : Nat`. -/
theorem gammaEncode_gammaDecode (n : Nat) :
    let (v, r) := gammaDecode n
    gammaEncode v r = n := by
  unfold gammaDecode gammaEncode
  dsimp only
  generalize hp : n + 1 = p
  generalize hz : trailingZeros p = z
  generalize hsh : p / 2 ^ (z + 1) = shifted
  generalize ht : shifted % 2 ^ z = t
  generalize hrem : shifted / 2 ^ z = rem
  have hpowZ_pos : 0 < 2 ^ z := pow2_pos z
  have ht_lt : t < 2 ^ z := by rw [← ht]; exact Nat.mod_lt shifted hpowZ_pos
  have hblock : 2 ^ z - 1 + t + 1 = 2 ^ z + t := by omega
  rw [hblock]
  have hpowZ1 : 2 ^ (z + 1) = 2 * 2 ^ z := by rw [Nat.pow_succ, Nat.mul_comm]
  have hlog : ilog2 (2 ^ z + t) = z :=
    ilog2_unique (2 ^ z + t) z (by omega) (by omega)
  rw [hlog]
  have hsub : 2 ^ z + t - 2 ^ z = t := by omega
  rw [hsub]
  rw [gamma_p_factor z t rem]
  have hshifted : t + rem * 2 ^ z = shifted := by
    have hdm := Nat.div_add_mod shifted (2 ^ z)
    rw [hrem, ht, Nat.mul_comm] at hdm
    omega
  rw [hshifted]
  have hdecomp := pos_decomp_trailingZeros p (by omega)
  rw [hz, hsh] at hdecomp
  rw [← hdecomp, ← hp]
  omega

/-- Affine progression law: for any fixed `v`, `gammaEncode v r` is affine in `r` with stride `2 ^ (2 * ilog2 (v + 1) + 1)`. -/
theorem gammaEncode_affine (v r : Nat) :
    gammaEncode v r = gammaEncode v 0 + 2 ^ (2 * ilog2 (v + 1) + 1) * r := by
  unfold gammaEncode
  dsimp only
  have hpow_pos : 0 < 2 ^ ilog2 (v + 1) := pow2_pos (ilog2 (v + 1))
  have hcomm : r * 2 ^ (2 * ilog2 (v + 1) + 1) = 2 ^ (2 * ilog2 (v + 1) + 1) * r :=
    Nat.mul_comm _ _
  rw [Nat.zero_mul, Nat.add_zero, hcomm]
  omega

/-- Affine step law for `gammaEncode` at `val = 0`: `gammaEncode 0 r = 2 * r`. -/
theorem gammaEncode_zero (r : Nat) : gammaEncode 0 r = 2 * r := by
  unfold gammaEncode
  have hlog : ilog2 1 = 0 := by rw [ilog2]; simp
  simp [hlog]
  omega

/-- Exact decode of `2 * r` recovers `(0, r)`. -/
theorem gammaDecode_even (r : Nat) : gammaDecode (2 * r) = (0, r) := by
  rw [← gammaEncode_zero r, gammaDecode_gammaEncode]

end Pimp.Gamma
