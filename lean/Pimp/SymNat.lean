/-!
# Pimp Symbolic Natural Number & Generalized Euler Power-Tower Modulo (`Pimp.SymNat`)

Machine-checked zero-`sorry`, zero-Mathlib, zero-custom-axiom proofs of:
- `perm_of_nodup_subset_len`: master pigeonhole list-permutation lemma.
- `totient_pos`, `totient_lt`: basic bounds on Euler's totient `φ(m)`.
- `euler_coprime`: Euler's theorem `a ^ φ(m) ≡ 1 (mod m)` for `Nat.Coprime a m`.
- `totient_mul_coprime`: multiplicativity `φ(u * v) = φ(u) * φ(v)` for coprime `u, v` (zero Bezout).
- `totient_prime_pow`, `le_totient_prime_pow`: prime-power totient `φ(p^k) = p^(k-1) * (p - 1)` and `k ≤ φ(p^k)`.
- `pow_mod_general`: Non-coprime generalized Euler power-tower modulo theorem:
  `∀ a b m, 0 < m → φ(m) ≤ b → a ^ b % m = a ^ (b % φ(m) + φ(m)) % m`.
- `tetrate_stabilize`: eventual stabilization of `a ^^ h mod m` for `a ≥ 2`, `h ≥ m`.
- `boundedEval_spec`, `evalMod_sound`: exactness of bounded evaluation and modular evaluation of `SymExpr`
  (including `lit | add | mul | pow | tetrate`).
-/

namespace Pimp.SymNat

/-! ## Master Pigeonhole Permutation Lemma & Core List Helpers -/

/-- If `l₁` has no duplicates, every element of `l₁` is in `l₂`, and `l₁.length = l₂.length`,
    then `l₁` is a permutation of `l₂`. -/
theorem perm_of_nodup_subset_len {α : Type} [DecidableEq α] :
    ∀ {l₁ l₂ : List α},
      l₁.Nodup → (∀ x, x ∈ l₁ → x ∈ l₂) → l₁.length = l₂.length → l₁.Perm l₂
  | [], l₂, _, _, hlen => by
      cases l₂ with
      | nil => exact List.Perm.nil
      | cons _ _ => simp at hlen
  | a :: as, l₂, hnd, hsub, hlen => by
      have ha_notin : a ∉ as := (List.nodup_cons.mp hnd).1
      have has_nd : as.Nodup := (List.nodup_cons.mp hnd).2
      have ha_in : a ∈ l₂ := hsub a (by simp)
      have hsub' : ∀ x, x ∈ as → x ∈ l₂.erase a := by
        intro x hx
        have hne : x ≠ a := fun heq => ha_notin (heq ▸ hx)
        exact (List.mem_erase_of_ne hne).mpr (hsub x (by simp [hx]))
      have hlen' : as.length = (l₂.erase a).length := by
        rw [List.length_erase_of_mem ha_in]
        simp only [List.length_cons] at hlen
        omega
      have ih := perm_of_nodup_subset_len has_nd hsub' hlen'
      exact (List.Perm.cons a ih).trans (List.perm_cons_erase ha_in).symm

private theorem nodup_filter {α : Type} (p : α → Bool) :
    ∀ {l : List α}, l.Nodup → (l.filter p).Nodup
  | [], _ => List.nodup_nil
  | a :: as, hnd => by
      have ha : a ∉ as := (List.nodup_cons.mp hnd).1
      have has : as.Nodup := (List.nodup_cons.mp hnd).2
      simp only [List.filter_cons]
      cases p a with
      | false => exact nodup_filter p has
      | true =>
        refine List.nodup_cons.mpr ⟨?_, nodup_filter p has⟩
        intro hmem
        exact ha (List.mem_filter.mp hmem).1

private theorem nodup_map_on {α β : Type} {f : α → β} :
    ∀ {l : List α}, l.Nodup → (∀ x, x ∈ l → ∀ y, y ∈ l → f x = f y → x = y) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: as, hnd, hinj => by
      have ha : a ∉ as := (List.nodup_cons.mp hnd).1
      have has : as.Nodup := (List.nodup_cons.mp hnd).2
      simp only [List.map_cons]
      refine List.nodup_cons.mpr ⟨?_, nodup_map_on has (fun x hx y hy h => hinj x (by simp [hx]) y (by simp [hy]) h)⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
      have heq : y = a := hinj y (by simp [hy]) a (by simp) hfy
      exact ha (heq ▸ hy)

private theorem nodup_subset_length_le {α : Type} [DecidableEq α] :
    ∀ {a b : List α}, a.Nodup → (∀ x, x ∈ a → x ∈ b) → a.length ≤ b.length
  | [], _, _, _ => Nat.zero_le _
  | y :: ys, b, hnd, hsub => by
      have hy_notin : y ∉ ys := (List.nodup_cons.mp hnd).1
      have hys_nd : ys.Nodup := (List.nodup_cons.mp hnd).2
      have hy_in : y ∈ b := hsub y (by simp)
      have hsub' : ∀ z, z ∈ ys → z ∈ b.erase y := by
        intro z hz
        have hne : z ≠ y := fun h => hy_notin (h ▸ hz)
        exact (List.mem_erase_of_ne hne).mpr (hsub z (by simp [hz]))
      have hrec := nodup_subset_length_le hys_nd hsub'
      rw [List.length_erase_of_mem hy_in] at hrec
      have hb_pos : 0 < b.length := List.length_pos_of_mem hy_in
      simp only [List.length_cons]
      omega

/-! ## Coprimes & Euler's Totient Function -/

/-- List of natural numbers `< m` coprime to `m`. -/
def coprimes (m : Nat) : List Nat :=
  (List.range m).filter (fun x => decide (Nat.Coprime x m))

/-- Euler's totient function `φ(m) = |{x < m | gcd(x, m) = 1}|`. -/
def totient (m : Nat) : Nat :=
  (coprimes m).length

private theorem mem_coprimes_iff {x m : Nat} :
    x ∈ coprimes m ↔ x < m ∧ Nat.Coprime x m := by
  simp [coprimes, List.mem_filter, List.mem_range]

private theorem nodup_coprimes (m : Nat) : (coprimes m).Nodup :=
  nodup_filter _ List.nodup_range

/-- Euler's totient is strictly positive for all `m > 0`. -/
theorem totient_pos (m : Nat) (hm : 0 < m) : 0 < totient m := by
  unfold totient
  by_cases hm1 : m = 1
  · subst hm1
    have h0 : 0 ∈ coprimes 1 := mem_coprimes_iff.mpr ⟨by omega, Nat.coprime_one_right 0⟩
    exact List.length_pos_of_mem h0
  · have h1 : 1 ∈ coprimes m := mem_coprimes_iff.mpr ⟨by omega, Nat.coprime_one_left m⟩
    exact List.length_pos_of_mem h1

/-- For `m ≥ 2`, `φ(m) < m` (since `0` is not coprime to `m`). -/
theorem totient_lt (m : Nat) (hm : 2 ≤ m) : totient m < m := by
  unfold totient coprimes
  have hle : ((List.range m).filter (fun x => decide (Nat.Coprime x m))).length <
      (List.range m).length := by
    rw [List.length_filter_lt_length_iff_exists]
    refine ⟨0, List.mem_range.mpr (by omega), ?_⟩
    simp only [decide_eq_true_eq]
    intro hcop
    unfold Nat.Coprime at hcop
    rw [Nat.gcd_zero_left] at hcop
    omega
  simpa only [List.length_range] using hle

/-! ## Euler's Theorem (`euler_coprime`) -/

private def listProd : List Nat → Nat
  | [] => 1
  | x :: xs => x * listProd xs

private theorem listProd_perm {l₁ l₂ : List Nat} (h : l₁.Perm l₂) :
    listProd l₁ = listProd l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [listProd, ih]
  | swap x y l => simp only [listProd]; rw [Nat.mul_left_comm]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem listProd_map_mul_mod (a m : Nat) :
    ∀ l : List Nat,
      listProd (l.map (fun x => (a * x) % m)) % m = (a ^ l.length * listProd l) % m
  | [] => by simp [listProd]
  | x :: xs => by
      simp only [List.map_cons, listProd, List.length_cons]
      rw [Nat.mul_mod, Nat.mod_mod, listProd_map_mul_mod a m xs, ← Nat.mul_mod]
      have hpow : a ^ (xs.length + 1) = a * a ^ xs.length := by
        rw [Nat.pow_succ, Nat.mul_comm]
      have hrearr : a * x * (a ^ xs.length * listProd xs) =
          a * a ^ xs.length * (x * listProd xs) := by
        calc
          a * x * (a ^ xs.length * listProd xs)
              = a * (x * (a ^ xs.length * listProd xs)) := by rw [Nat.mul_assoc]
          _   = a * (a ^ xs.length * (x * listProd xs)) := by rw [Nat.mul_left_comm x]
          _   = a * a ^ xs.length * (x * listProd xs) := by rw [Nat.mul_assoc]
      rw [hpow, hrearr]

private theorem coprime_listProd (m : Nat) :
    ∀ l : List Nat, (∀ x, x ∈ l → Nat.Coprime x m) → Nat.Coprime (listProd l) m
  | [], _ => Nat.coprime_one_left m
  | x :: xs, h => by
      simp only [listProd]
      exact (h x (by simp)).mul_left (coprime_listProd m xs (fun y hy => h y (by simp [hy])))

private theorem gcd_mod_left (x m : Nat) : Nat.gcd (x % m) m = Nat.gcd x m := by
  have h := Nat.gcd_rec m x
  rw [Nat.gcd_comm m x] at h
  exact h.symm

private theorem coprime_mod_left_iff (x m : Nat) :
    Nat.Coprime (x % m) m ↔ Nat.Coprime x m := by
  unfold Nat.Coprime
  rw [gcd_mod_left]

private theorem mod_eq_imp_dvd_sub {x y m : Nat} (hle : x ≤ y) (hmod : x % m = y % m) :
    m ∣ (y - x) := by
  have hx := Nat.div_add_mod x m
  have hy := Nat.div_add_mod y m
  have hq : x / m ≤ y / m := Nat.div_le_div_right hle
  refine ⟨y / m - x / m, ?_⟩
  rw [Nat.mul_sub_left_distrib]
  omega

private theorem mod_eq_of_dvd_sub {x y m : Nat} (hle : x ≤ y) (hdvd : m ∣ (y - x)) :
    x % m = y % m := by
  rcases hdvd with ⟨k, hk⟩
  have hy : y = x + m * k := by omega
  rw [hy, Nat.add_mul_mod_self_left]

private theorem mod_eq_of_mod_eq_coprime {x y u v : Nat} (hcop : Nat.Coprime u v)
    (hu : x % u = y % u) (hv : x % v = y % v) : x % (u * v) = y % (u * v) := by
  by_cases hle : x ≤ y
  · have hdu : u ∣ (y - x) := mod_eq_imp_dvd_sub hle hu
    have hdv : v ∣ (y - x) := mod_eq_imp_dvd_sub hle hv
    exact mod_eq_of_dvd_sub hle (hcop.mul_dvd_of_dvd_of_dvd hdu hdv)
  · have hle' : y ≤ x := by omega
    have hdu : u ∣ (x - y) := mod_eq_imp_dvd_sub hle' hu.symm
    have hdv : v ∣ (x - y) := mod_eq_imp_dvd_sub hle' hv.symm
    exact (mod_eq_of_dvd_sub hle' (hcop.mul_dvd_of_dvd_of_dvd hdu hdv)).symm

private theorem mul_mod_inj_coprime {a m x y : Nat} (hcop : Nat.Coprime a m)
    (hx : x < m) (hy : y < m) (heq : (a * x) % m = (a * y) % m) : x = y := by
  by_cases hle : x ≤ y
  · have hdvd : m ∣ (a * y - a * x) := mod_eq_imp_dvd_sub (Nat.mul_le_mul_left a hle) heq
    rw [← Nat.mul_sub_left_distrib] at hdvd
    have hdvd' : m ∣ (y - x) := hcop.symm.dvd_of_dvd_mul_left hdvd
    rcases hdvd' with ⟨k, hk⟩
    cases k with
    | zero => omega
    | succ k' =>
      have : m ≤ y - x := by rw [hk, Nat.mul_succ]; omega
      omega
  · have hle' : y ≤ x := by omega
    have hdvd : m ∣ (a * x - a * y) := mod_eq_imp_dvd_sub (Nat.mul_le_mul_left a hle') heq.symm
    rw [← Nat.mul_sub_left_distrib] at hdvd
    have hdvd' : m ∣ (x - y) := hcop.symm.dvd_of_dvd_mul_left hdvd
    rcases hdvd' with ⟨k, hk⟩
    cases k with
    | zero => omega
    | succ k' =>
      have : m ≤ x - y := by rw [hk, Nat.mul_succ]; omega
      omega

/-- Euler's theorem: for any `m > 0` and `a` coprime to `m`, `a ^ φ(m) % m = 1 % m`. -/
theorem euler_coprime (a m : Nat) (hm : 0 < m) (hcop : Nat.Coprime a m) :
    a ^ totient m % m = 1 % m := by
  by_cases hm1 : m = 1
  · subst hm1; simp [Nat.mod_one]
  have hm2 : 2 ≤ m := by omega
  have ha_pos : 0 < a := by
    by_cases ha0 : a = 0
    · subst ha0
      unfold Nat.Coprime at hcop
      rw [Nat.gcd_zero_left] at hcop
      omega
    · omega
  let L := coprimes m
  let L' := L.map (fun x => (a * x) % m)
  have hL_nd : L.Nodup := nodup_coprimes m
  have hL'_nd : L'.Nodup := by
    refine nodup_map_on hL_nd ?_
    intro x hx y hy heq
    exact mul_mod_inj_coprime hcop (mem_coprimes_iff.mp hx).1 (mem_coprimes_iff.mp hy).1 heq
  have hsub : ∀ z, z ∈ L' → z ∈ L := by
    intro z hz
    rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
    have hx' := mem_coprimes_iff.mp hx
    exact mem_coprimes_iff.mpr ⟨Nat.mod_lt _ hm, (coprime_mod_left_iff _ _).mpr (hcop.mul_left hx'.2)⟩
  have hlen : L'.length = L.length := List.length_map _
  have hperm : L'.Perm L := perm_of_nodup_subset_len hL'_nd hsub hlen
  have hprod_eq : listProd L' % m = listProd L % m := by rw [listProd_perm hperm]
  rw [listProd_map_mul_mod] at hprod_eq
  have hP_cop : Nat.Coprime (listProd L) m :=
    coprime_listProd m L (fun x hx => (mem_coprimes_iff.mp hx).2)
  have hpow_pos : 1 ≤ a ^ L.length := Nat.pow_pos ha_pos
  have hle : listProd L ≤ a ^ L.length * listProd L := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (listProd L) hpow_pos
  have hdvd : m ∣ (a ^ L.length * listProd L - listProd L) :=
    mod_eq_imp_dvd_sub hle hprod_eq.symm
  have hfac : a ^ L.length * listProd L - listProd L = (a ^ L.length - 1) * listProd L := by
    rw [Nat.sub_mul, Nat.one_mul]
  rw [hfac] at hdvd
  have hdvd' : m ∣ (a ^ L.length - 1) := hP_cop.symm.dvd_of_dvd_mul_right hdvd
  have hres := mod_eq_of_dvd_sub hpow_pos hdvd'
  exact hres.symm

/-! ## Multiplicativity of Totient (`totient_mul_coprime`, Zero Bezout) -/

private theorem length_flatMap_const {α β : Type} (l : List α) (f : α → List β) (k : Nat)
    (hk : ∀ x, x ∈ l → (f x).length = k) :
    (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [hk a (by simp), ih (fun x hx => hk x (by simp [hx])), Nat.succ_mul, Nat.add_comm]

private theorem mem_flatMap_map_iff {α β : Type} {l₁ : List α} {l₂ : List β} {p : α × β} :
    p ∈ l₁.flatMap (fun a => l₂.map (fun b => (a, b))) ↔ p.1 ∈ l₁ ∧ p.2 ∈ l₂ := by
  cases p with
  | mk a b =>
    simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro ⟨a', ha', b', hb', rfl, rfl⟩
      exact ⟨ha', hb'⟩
    · rintro ⟨ha, hb⟩
      exact ⟨a, ha, b, hb, rfl, rfl⟩

private theorem filter_flatMap_prod {α β : Type} (l₁ : List α) (l₂ : List β)
    (p : α → Bool) (q : β → Bool) :
    (l₁.flatMap (fun a => l₂.map (fun b => (a, b)))).filter (fun x => p x.1 && q x.2) =
      (l₁.filter p).flatMap (fun a => (l₂.filter q).map (fun b => (a, b))) := by
  induction l₁ with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.filter_append, List.filter_cons, ih]
    cases hp : p a with
    | false =>
      have hemp : (l₂.map (fun b => (a, b))).filter (fun x => p x.1 && q x.2) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        rcases List.mem_map.mp hx with ⟨b, _, rfl⟩
        simp [hp]
      simp [hemp]
    | true =>
      have hmap : (l₂.map (fun b => (a, b))).filter (fun x => p x.1 && q x.2) =
          (l₂.filter q).map (fun b => (a, b)) := by
        rw [List.filter_map]
        congr 1
        apply List.filter_congr
        intro b _
        simp [hp]
      simp [hmap]

private theorem decide_iff_eq {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    decide P = decide Q := by
  by_cases hp : P
  · have hq : Q := h.mp hp
    simp [hp, hq]
  · have hq : ¬ Q := fun q => hp (h.mpr q)
    simp [hp, hq]

/-- Multiplicativity of Euler's totient for coprime `u, v > 0`, proved purely via
    `perm_of_nodup_subset_len` and `Nat.Coprime.mul_dvd_of_dvd_of_dvd` (zero Bezout). -/
theorem totient_mul_coprime (u v : Nat) (hu : 0 < u) (hv : 0 < v) (hcop : Nat.Coprime u v) :
    totient (u * v) = totient u * totient v := by
  let f : Nat → Nat × Nat := fun x => (x % u, x % v)
  let A := (List.range (u * v)).map f
  let B := (List.range u).flatMap (fun a => (List.range v).map (fun b => (a, b)))
  have hA_nd : A.Nodup := by
    refine nodup_map_on List.nodup_range ?_
    intro x hx y hy heq
    have hx' : x < u * v := List.mem_range.mp hx
    have hy' : y < u * v := List.mem_range.mp hy
    have h1 : x % u = y % u := (Prod.mk.inj heq).1
    have h2 : x % v = y % v := (Prod.mk.inj heq).2
    have hmod := mod_eq_of_mod_eq_coprime hcop h1 h2
    rw [Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hy'] at hmod
    exact hmod
  have hsub : ∀ p, p ∈ A → p ∈ B := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨x, _, rfl⟩
    exact mem_flatMap_map_iff.mpr
      ⟨List.mem_range.mpr (Nat.mod_lt x hu), List.mem_range.mpr (Nat.mod_lt x hv)⟩
  have hlen : A.length = B.length := by
    have hA : A.length = u * v := by simp [A]
    have hB : B.length = u * v := by
      have h1 := length_flatMap_const (List.range u)
        (fun a => (List.range v).map (fun b => (a, b))) v (fun _ _ => by simp)
      simpa only [List.length_range] using h1
    rw [hA, hB]
  have hperm : A.Perm B := perm_of_nodup_subset_len hA_nd hsub hlen
  let pred : Nat × Nat → Bool :=
    fun p => decide (Nat.Coprime p.1 u) && decide (Nat.Coprime p.2 v)
  have hfilt : (A.filter pred).length = (B.filter pred).length :=
    (hperm.filter pred).length_eq
  have hLHS : (A.filter pred).length = totient (u * v) := by
    simp only [A, List.filter_map, List.length_map, totient, coprimes]
    congr 1
    apply List.filter_congr
    intro x _
    change (decide (Nat.Coprime (x % u) u) && decide (Nat.Coprime (x % v) v)) =
      decide (Nat.Coprime x (u * v))
    rw [decide_iff_eq (coprime_mod_left_iff x u), decide_iff_eq (coprime_mod_left_iff x v)]
    have hcm : Nat.Coprime x (u * v) ↔ Nat.Coprime x u ∧ Nat.Coprime x v := Nat.coprime_mul_iff_right
    rw [decide_iff_eq hcm]
    by_cases h1 : Nat.Coprime x u <;> by_cases h2 : Nat.Coprime x v <;> simp [h1, h2]
  have hRHS : (B.filter pred).length = totient u * totient v := by
    have hf := filter_flatMap_prod (List.range u) (List.range v)
      (fun a => decide (Nat.Coprime a u)) (fun b => decide (Nat.Coprime b v))
    change (B.filter pred).length = _
    rw [hf]
    have hl := length_flatMap_const (coprimes u)
      (fun a => (coprimes v).map (fun b => (a, b))) (totient v)
      (fun _ _ => by simp [totient])
    simpa [totient, coprimes] using hl
  rw [← hLHS, ← hRHS, hfilt]

/-! ## Primality, Least Factor, p-adic Split, and Prime-Power Totient -/

/-- Elementary primality predicate on `Nat`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

private def leastFactorAux (n d : Nat) : Nat → Nat
  | 0 => n
  | fuel + 1 =>
    if d * d > n then n
    else if n % d = 0 then d
    else leastFactorAux n (d + 1) fuel

/-- Smallest prime factor of `n` (for `n ≥ 2`). -/
def leastFactor (n : Nat) : Nat :=
  if n ≤ 1 then n else leastFactorAux n 2 n

private theorem leastFactorAux_spec (n : Nat) :
    ∀ (fuel d : Nat), 2 ≤ d → d ≤ n → n ≤ d + fuel →
      (∀ k, 2 ≤ k → k < d → ¬ (k ∣ n)) →
      let p := leastFactorAux n d fuel
      d ≤ p ∧ p ∣ n ∧ ∀ k, 2 ≤ k → k < p → ¬ (k ∣ n)
  | 0, d, _, hdn, hbound, hno => by
      have heq : d = n := by omega
      subst heq
      exact ⟨Nat.le_refl d, Nat.dvd_refl d, hno⟩
  | fuel + 1, d, hd2, hdn, hbound, hno => by
      unfold leastFactorAux
      by_cases hgt : d * d > n
      · simp only [hgt, ↓reduceIte]
        refine ⟨hdn, Nat.dvd_refl n, ?_⟩
        intro k hk2 _ hdvd
        by_cases hkd : k < d
        · exact hno k hk2 hkd hdvd
        · rcases hdvd with ⟨q, hq⟩
          have hq2 : 2 ≤ q := by
            cases q with
            | zero => simp at hq; omega
            | succ q' =>
              cases q' with
              | zero => simp at hq; omega
              | succ _ => omega
          have hqd : q < d := by
            by_cases hqlt : q < d
            · exact hqlt
            · exfalso
              have h1 : d ≤ k := by omega
              have h2 : d ≤ q := by omega
              have h3 : d * d ≤ k * q := Nat.mul_le_mul h1 h2
              omega
          exact hno q hq2 hqd ⟨k, by rw [Nat.mul_comm]; exact hq⟩
      · simp only [hgt, ↓reduceIte]
        by_cases hdiv : n % d = 0
        · simp only [hdiv, ↓reduceIte]
          exact ⟨Nat.le_refl d, Nat.dvd_of_mod_eq_zero hdiv, hno⟩
        · simp only [hdiv, ↓reduceIte]
          have hd1_le : d + 1 ≤ n := by
            have hdd : d * d ≤ n := by omega
            have h1 : d + 1 ≤ d * d := by
              have : 2 * d ≤ d * d := Nat.mul_le_mul_right d hd2
              omega
            omega
          have hno' : ∀ k, 2 ≤ k → k < d + 1 → ¬ (k ∣ n) := by
            intro k hk2 hklt hdvd
            by_cases hkd : k < d
            · exact hno k hk2 hkd hdvd
            · have hkeq : k = d := by omega
              subst hkeq
              exact hdiv (Nat.mod_eq_zero_of_dvd hdvd)
          have hrec := leastFactorAux_spec n fuel (d + 1) (by omega) hd1_le (by omega) hno'
          exact ⟨Nat.le_trans (by omega) hrec.1, hrec.2.1, hrec.2.2⟩

private theorem leastFactor_prime_and_dvd (n : Nat) (hn : 2 ≤ n) :
    IsPrime (leastFactor n) ∧ leastFactor n ∣ n := by
  have hne : ¬ (n ≤ 1) := by omega
  have hspec := leastFactorAux_spec n n 2 (Nat.le_refl 2) hn (by omega) (fun _ h1 h2 => by omega)
  have hlf : leastFactor n = leastFactorAux n 2 n := by simp [leastFactor, hne]
  rw [hlf]
  refine ⟨⟨hspec.1, ?_⟩, hspec.2.1⟩
  intro d hdvd
  by_cases hd0 : d = 0
  · subst hd0
    rcases hdvd with ⟨q, hq⟩
    simp at hq
    omega
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  · right
    have hd2 : 2 ≤ d := by omega
    have hd_le : d ≤ leastFactorAux n 2 n :=
      Nat.le_of_dvd (by omega) hdvd
    by_cases hlt : d < leastFactorAux n 2 n
    · exact absurd (Nat.dvd_trans hdvd hspec.2.1) (hspec.2.2 d hd2 hlt)
    · omega

/-- Factor out all powers of `p` from `n`, returning `(k, r)` with `n = p ^ k * r` and `¬ (p ∣ r)`. -/
def padicSplit (p n : Nat) : Nat × Nat :=
  if p ≤ 1 ∨ n = 0 then (0, n)
  else if n % p = 0 then
    let (k, r) := padicSplit p (n / p)
    (k + 1, r)
  else (0, n)
termination_by n
decreasing_by
  exact Nat.div_lt_self (by omega) (by omega)

private theorem padicSplit_spec (p : Nat) (hp : 2 ≤ p) :
    ∀ n : Nat, 0 < n →
      let (k, r) := padicSplit p n
      n = p ^ k * r ∧ 0 < r ∧ ¬ (p ∣ r) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    unfold padicSplit
    have hnot : ¬ (p ≤ 1 ∨ n = 0) := by omega
    simp only [hnot, ↓reduceIte]
    by_cases hdiv : n % p = 0
    · simp only [hdiv, ↓reduceIte]
      have hlt : n / p < n := Nat.div_lt_self hn (by omega)
      have hpos : 0 < n / p := by
        have hdm := Nat.div_add_mod n p
        rw [hdiv, Nat.add_zero] at hdm
        cases hq : n / p with
        | zero => rw [hq, Nat.mul_zero] at hdm; omega
        | succ _ => omega
      have hrec := ih (n / p) hlt hpos
      cases hs : padicSplit p (n / p) with
      | mk k r =>
        rw [hs] at hrec
        dsimp only at hrec ⊢
        refine ⟨?_, hrec.2.1, hrec.2.2⟩
        have hdm := Nat.div_add_mod n p
        rw [hdiv, Nat.add_zero] at hdm
        rw [Nat.pow_succ, Nat.mul_comm (p ^ k) p, Nat.mul_assoc, ← hrec.1]
        exact hdm.symm
    · simp only [hdiv, ↓reduceIte]
      refine ⟨by simp, hn, ?_⟩
      intro hdvd
      exact hdiv (Nat.mod_eq_zero_of_dvd hdvd)

private theorem prime_coprime_of_not_dvd {p a : Nat} (hp : IsPrime p) (hnd : ¬ (p ∣ a)) :
    Nat.Coprime p a := by
  unfold Nat.Coprime
  have hdvd_p : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 _ hdvd_p with h1 | heq
  · exact h1
  · exfalso
    have hdvd_a : Nat.gcd p a ∣ a := Nat.gcd_dvd_right p a
    rw [heq] at hdvd_a
    exact hnd hdvd_a

private theorem coprime_prime_pow_iff {p k x : Nat} (hp : IsPrime p) (hk : 1 ≤ k) :
    Nat.Coprime x (p ^ k) ↔ ¬ (p ∣ x) := by
  constructor
  · intro hcop hdvd
    have hpk : p ∣ p ^ k := by
      have hk' : k = (k - 1) + 1 := by omega
      rw [hk', Nat.pow_succ]
      exact Nat.dvd_mul_left p _
    have h1 : p ∣ Nat.gcd x (p ^ k) := Nat.dvd_gcd hdvd hpk
    rw [hcop] at h1
    have hle : p ≤ 1 := Nat.le_of_dvd (by omega) h1
    have := hp.1
    omega
  · intro hnd
    exact (prime_coprime_of_not_dvd hp hnd).symm.pow_right k

private theorem dvd_pow_of_dvd {a b : Nat} (h : a ∣ b) : ∀ k : Nat, a ^ k ∣ b ^ k
  | 0 => Nat.dvd_refl 1
  | k + 1 => by
      rw [Nat.pow_succ, Nat.pow_succ]
      exact Nat.mul_dvd_mul (dvd_pow_of_dvd h k) h

private theorem length_filter_dvd_range (p q : Nat) (hp : 0 < p) :
    ((List.range (p * q)).filter (fun x => decide (p ∣ x))).length = q := by
  let L₁ := (List.range q).map (fun j => p * j)
  let L₂ := (List.range (p * q)).filter (fun x => decide (p ∣ x))
  have h1_nd : L₁.Nodup :=
    nodup_map_on List.nodup_range (fun _ _ _ _ hij => Nat.eq_of_mul_eq_mul_left hp hij)
  have h2_nd : L₂.Nodup := nodup_filter _ List.nodup_range
  have hsub1 : ∀ x, x ∈ L₁ → x ∈ L₂ := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
    have hj' : j < q := List.mem_range.mp hj
    simp only [L₂, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨Nat.mul_lt_mul_of_pos_left hj' hp, ⟨j, rfl⟩⟩
  have hsub2 : ∀ x, x ∈ L₂ → x ∈ L₁ := by
    intro x hx
    simp only [L₂, List.mem_filter, List.mem_range, decide_eq_true_eq] at hx
    rcases hx.2 with ⟨j, rfl⟩
    have hj : j < q := Nat.lt_of_mul_lt_mul_left hx.1
    exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
  have hle1 : L₁.length ≤ L₂.length := nodup_subset_length_le h1_nd hsub1
  have hle2 : L₂.length ≤ L₁.length := nodup_subset_length_le h2_nd hsub2
  have hL1 : L₁.length = q := by simp [L₁]
  exact (Nat.le_antisymm hle2 hle1).trans hL1

private theorem length_filter_add_not {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p a <;> simp <;> omega

/-- Prime-power Euler totient formula: `φ(p ^ k) = p ^ (k - 1) * (p - 1)` for prime `p` and `k ≥ 1`. -/
theorem totient_prime_pow (p k : Nat) (hp : IsPrime p) (hk : 1 ≤ k) :
    totient (p ^ k) = p ^ (k - 1) * (p - 1) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have hpk : p ^ k = p * p ^ (k - 1) := by
    have hkeq : k = (k - 1) + 1 := by omega
    conv => lhs; rw [hkeq, Nat.pow_succ, Nat.mul_comm]
  have htot_eq : totient (p ^ k) =
      ((List.range (p ^ k)).filter (fun x => !decide (p ∣ x))).length := by
    unfold totient coprimes
    congr 1
    apply List.filter_congr
    intro x _
    rw [decide_iff_eq (coprime_prime_pow_iff hp hk)]
    by_cases hdvd : p ∣ x <;> simp [hdvd]
  have hpart := length_filter_add_not (List.range (p ^ k)) (fun x => decide (p ∣ x))
  rw [List.length_range, ← htot_eq] at hpart
  have hmul : ((List.range (p ^ k)).filter (fun x => decide (p ∣ x))).length = p ^ (k - 1) := by
    rw [hpk]
    exact length_filter_dvd_range p (p ^ (k - 1)) hp_pos
  rw [hmul] at hpart
  have hsub : p ^ (k - 1) * (p - 1) = p ^ k - p ^ (k - 1) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one, hpk, Nat.mul_comm]
  omega

private theorem le_two_pow_pred : ∀ k : Nat, 1 ≤ k → k ≤ 2 ^ (k - 1)
  | 0, hk => by omega
  | 1, _ => by simp
  | k + 2, _ => by
      have ih := le_two_pow_pred (k + 1) (by omega)
      have h1 : (k + 2) - 1 = (k + 1 - 1) + 1 := by omega
      rw [h1, Nat.pow_succ]
      omega

/-- Prime-power totient bound: `k ≤ φ(p ^ k)` for every prime `p` and exponent `k`. -/
theorem le_totient_prime_pow (p k : Nat) (hp : IsPrime p) : k ≤ totient (p ^ k) := by
  cases k with
  | zero => exact Nat.zero_le _
  | succ k' =>
    rw [totient_prime_pow p (k' + 1) hp (by omega)]
    have hp2 : 2 ≤ p := hp.1
    have hpow : 2 ^ k' ≤ p ^ k' := Nat.pow_le_pow_left hp2 k'
    have h1 : 1 ≤ p - 1 := by omega
    have h2 : k' + 1 ≤ 2 ^ k' := by simpa using le_two_pow_pred (k' + 1) (by omega)
    have h3 : 2 ^ k' ≤ p ^ k' * (p - 1) := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul hpow h1
    simpa only [Nat.add_sub_cancel] using Nat.le_trans h2 h3

/-! ## Flagship Theorem: Non-Coprime Generalized Euler Power-Tower Modulo -/

private theorem pow_mod_coprime_reduce (a b m : Nat) (hm : 0 < m)
    (hcop : Nat.Coprime a m) :
    a ^ b % m = a ^ (b % totient m) % m := by
  have hdm : totient m * (b / totient m) + b % totient m = b := Nat.div_add_mod b (totient m)
  conv => lhs; rw [← hdm, Nat.pow_add, Nat.pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod, euler_coprime a m hm hcop]
  have h1 : (1 % m) ^ (b / totient m) % m = 1 % m := by
    rw [← Nat.pow_mod, Nat.one_pow]
  rw [h1, ← Nat.mul_mod, Nat.one_mul]

private theorem add_mod_dvd {b φ φ' : Nat} (hdvd : φ' ∣ φ) :
    (b % φ + φ) % φ' = b % φ' := by
  rcases hdvd with ⟨k, rfl⟩
  have hdm := Nat.div_add_mod b (φ' * k)
  have h2 : (b % (φ' * k) + φ' * k) % φ' = (b % (φ' * k)) % φ' := by
    rw [Nat.add_mul_mod_self_left]
  rw [h2]
  have h3 : b = b % (φ' * k) + φ' * (k * (b / (φ' * k))) := by
    have : φ' * k * (b / (φ' * k)) = φ' * (k * (b / (φ' * k))) := Nat.mul_assoc _ _ _
    omega
  conv => rhs; rw [h3, Nat.add_mul_mod_self_left]

private theorem pow_mod_general_aux :
    ∀ (m a b : Nat), 0 < m → totient m ≤ b →
      a ^ b % m = a ^ (b % totient m + totient m) % m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro a b hm hb
    by_cases hm1 : m = 1
    · subst hm1; simp [Nat.mod_one]
    have hm2 : 2 ≤ m := by omega
    have ⟨hp_prime, hp_dvd⟩ := leastFactor_prime_and_dvd m hm2
    let p := leastFactor m
    have hsplit := padicSplit_spec p hp_prime.1 m hm
    cases hs : padicSplit p m with
    | mk k r =>
      rw [hs] at hsplit
      dsimp only at hsplit
      have hm_eq : m = p ^ k * r := hsplit.1
      have hr_pos : 0 < r := hsplit.2.1
      have hnd_r : ¬ (p ∣ r) := hsplit.2.2
      have hk_pos : 1 ≤ k := by
        cases k with
        | zero =>
          simp only [Nat.pow_zero, Nat.one_mul] at hm_eq
          have hp_dvd_r : p ∣ r := hm_eq ▸ hp_dvd
          exact absurd hp_dvd_r hnd_r
        | succ _ => omega
      by_cases hr1 : r = 1
      · -- Prime-power case: m = p ^ k
        have hm_pk : m = p ^ k := by rw [hm_eq, hr1, Nat.mul_one]
        by_cases hpa : p ∣ a
        · -- Non-coprime prime-power case: p ∣ a
          have hk_le_phi : k ≤ totient m := by
            rw [hm_pk]; exact le_totient_prime_pow p k hp_prime
          have hdvd_pow : ∀ e : Nat, k ≤ e → m ∣ a ^ e := by
            intro e he
            rw [hm_pk]
            have hpk_ak : p ^ k ∣ a ^ k := dvd_pow_of_dvd hpa k
            have hak_ae : a ^ k ∣ a ^ e := Nat.pow_dvd_pow a he
            exact Nat.dvd_trans hpk_ak hak_ae
          have hL : a ^ b % m = 0 := Nat.mod_eq_zero_of_dvd (hdvd_pow b (Nat.le_trans hk_le_phi hb))
          have hR : a ^ (b % totient m + totient m) % m = 0 :=
            Nat.mod_eq_zero_of_dvd (hdvd_pow _ (Nat.le_trans hk_le_phi (Nat.le_add_left _ _)))
          rw [hL, hR]
        · -- Coprime prime-power case: gcd(a, p^k) = 1
          have hcop : Nat.Coprime a m := by
            rw [hm_pk]; exact (coprime_prime_pow_iff hp_prime hk_pos).mpr hpa
          rw [pow_mod_coprime_reduce a b m hm hcop]
          rw [pow_mod_coprime_reduce a (b % totient m + totient m) m hm hcop]
          rw [Nat.add_mod_right, Nat.mod_mod]
      · -- Composite split case: m = u * r with 1 < u < m, 1 < r < m, gcd(u, r) = 1
        have hu_ge2 : 2 ≤ p ^ k := by
          have h1 : p ^ 1 ≤ p ^ k := Nat.pow_le_pow_right (by have := hp_prime.1; omega) hk_pos
          have := hp_prime.1
          simp only [Nat.pow_one] at h1
          omega
        have hu_pos : 0 < p ^ k := by omega
        have hr_ge2 : 2 ≤ r := by omega
        have hu_lt : p ^ k < m := by
          have h1 : p ^ k * 2 ≤ p ^ k * r := Nat.mul_le_mul_left (p ^ k) hr_ge2
          omega
        have hr_lt : r < m := by
          have h1 : 2 * r ≤ p ^ k * r := Nat.mul_le_mul_right r hu_ge2
          omega
        have hcop_ur : Nat.Coprime (p ^ k) r :=
          (prime_coprime_of_not_dvd hp_prime hnd_r).pow_left k
        have hphi_mul : totient m = totient (p ^ k) * totient r := by
          rw [hm_eq]; exact totient_mul_coprime (p ^ k) r hu_pos hr_pos hcop_ur
        have hphi_u_pos : 0 < totient (p ^ k) := totient_pos (p ^ k) hu_pos
        have hphi_r_pos : 0 < totient r := totient_pos r hr_pos
        have hphi_u_le : totient (p ^ k) ≤ totient m := by
          rw [hphi_mul]
          simpa only [Nat.mul_one] using Nat.mul_le_mul_left (totient (p ^ k)) hphi_r_pos
        have hphi_r_le : totient r ≤ totient m := by
          rw [hphi_mul]
          simpa only [Nat.one_mul] using Nat.mul_le_mul_right (totient r) hphi_u_pos
        have hmod_u : a ^ b % (p ^ k) = a ^ (b % totient m + totient m) % (p ^ k) := by
          rw [ih (p ^ k) hu_lt a b hu_pos (Nat.le_trans hphi_u_le hb)]
          rw [ih (p ^ k) hu_lt a (b % totient m + totient m) hu_pos
            (Nat.le_trans hphi_u_le (Nat.le_add_left _ _))]
          have hdvd_u : totient (p ^ k) ∣ totient m := ⟨totient r, hphi_mul⟩
          rw [add_mod_dvd hdvd_u]
        have hmod_r : a ^ b % r = a ^ (b % totient m + totient m) % r := by
          rw [ih r hr_lt a b hr_pos (Nat.le_trans hphi_r_le hb)]
          rw [ih r hr_lt a (b % totient m + totient m) hr_pos
            (Nat.le_trans hphi_r_le (Nat.le_add_left _ _))]
          have hdvd_r : totient r ∣ totient m := ⟨totient (p ^ k), by rw [hphi_mul, Nat.mul_comm]⟩
          rw [add_mod_dvd hdvd_r]
        have hres := mod_eq_of_mod_eq_coprime hcop_ur hmod_u hmod_r
        rwa [← hm_eq] at hres

/-- **Flagship Theorem (`pow_mod_general`)**: Non-coprime generalized Euler power-tower modulo.
    For ALL `a, b : Nat` and `m > 0`, whenever `φ(m) ≤ b`:
    `a ^ b % m = a ^ (b % φ(m) + φ(m)) % m`. -/
theorem pow_mod_general (a b m : Nat) (hm : 0 < m) (hb : totient m ≤ b) :
    a ^ b % m = a ^ (b % totient m + totient m) % m :=
  pow_mod_general_aux m a b hm hb

/-! ## Symbolic Arithmetic Expressions, Tetration Stabilization & Sound Modular Evaluation -/

/-- Exact natural-number tetration `a ^^ h` (`a ^^ 0 = 1`, `a ^^ (h + 1) = a ^ (a ^^ h)`). -/
def tetrateNat (a : Nat) : Nat → Nat
  | 0 => 1
  | h + 1 => a ^ tetrateNat a h

/-- Symbolic natural-number arithmetic expression supporting literals, `+`, `*`, `^`, and tetration. -/
inductive SymExpr where
  | lit (n : Nat)
  | add (x y : SymExpr)
  | mul (x y : SymExpr)
  | pow (x y : SymExpr)
  | tetrate (a h : Nat)
  deriving DecidableEq, Repr

/-- Exact mathematical denotation of a `SymExpr`. -/
def SymExpr.eval : SymExpr → Nat
  | .lit n => n
  | .add x y => x.eval + y.eval
  | .mul x y => x.eval * y.eval
  | .pow x y => x.eval ^ y.eval
  | .tetrate a h => tetrateNat a h

private theorem lt_two_pow : ∀ n : Nat, n < 2 ^ n
  | 0 => by simp
  | n + 1 => by
      have ih := lt_two_pow n
      rw [Nat.pow_succ]
      omega

private theorem le_tetrateNat (a : Nat) (ha : 2 ≤ a) : ∀ h : Nat, h ≤ tetrateNat a h
  | 0 => by simp [tetrateNat]
  | h + 1 => by
      have ih := le_tetrateNat a ha h
      simp only [tetrateNat]
      have h1 : 2 ^ h ≤ a ^ h := Nat.pow_le_pow_left ha h
      have h2 : a ^ h ≤ a ^ tetrateNat a h := Nat.pow_le_pow_right (by omega) ih
      have h3 : h < 2 ^ h := lt_two_pow h
      omega

/-- Eventual modular stabilization of tetration: for any base `a ≥ 2` and modulus `m > 0`,
    all tower heights `h₁, h₂ ≥ m` yield the exact same residue modulo `m`. -/
theorem tetrate_stabilize :
    ∀ (m a h₁ h₂ : Nat), 2 ≤ a → 0 < m → m ≤ h₁ → m ≤ h₂ →
      tetrateNat a h₁ % m = tetrateNat a h₂ % m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro a h₁ h₂ ha hm hh1 hh2
    by_cases hm1 : m = 1
    · subst hm1; simp [Nat.mod_one]
    have hm2 : 2 ≤ m := by omega
    have hphi_pos : 0 < totient m := totient_pos m hm
    have hphi_lt : totient m < m := totient_lt m hm2
    cases h₁ with
    | zero => omega
    | succ h₁' =>
      cases h₂ with
      | zero => omega
      | succ h₂' =>
        have hh1' : totient m ≤ h₁' := by omega
        have hh2' : totient m ≤ h₂' := by omega
        have ht1 : totient m ≤ tetrateNat a h₁' := Nat.le_trans hh1' (le_tetrateNat a ha h₁')
        have ht2 : totient m ≤ tetrateNat a h₂' := Nat.le_trans hh2' (le_tetrateNat a ha h₂')
        simp only [tetrateNat]
        rw [pow_mod_general a (tetrateNat a h₁') m hm ht1]
        rw [pow_mod_general a (tetrateNat a h₂') m hm ht2]
        rw [ih (totient m) hphi_lt a h₁' h₂' ha hphi_pos hh1' hh2']

/-- Bounded exponentiation: returns `some (a ^ b)` iff `a ^ b < cap`, else `none`. -/
def boundedPow (cap a b : Nat) : Option Nat :=
  if cap = 0 then none
  else if b = 0 then if 1 < cap then some 1 else none
  else if a = 0 then some 0
  else if a = 1 then if 1 < cap then some 1 else none
  else if cap ≤ b then none
  else
    let v := a ^ b
    if v < cap then some v else none

private theorem boundedPow_spec (cap a b : Nat) :
    (∀ v, boundedPow cap a b = some v → a ^ b = v ∧ v < cap) ∧
    (boundedPow cap a b = none → cap ≤ a ^ b) := by
  unfold boundedPow
  by_cases hcap : cap = 0
  · subst hcap; simp
  simp only [hcap, ↓reduceIte]
  by_cases hb0 : b = 0
  · subst hb0
    simp only [↓reduceIte, Nat.pow_zero]
    split <;> simp_all <;> omega
  simp only [hb0, ↓reduceIte]
  by_cases ha0 : a = 0
  · subst ha0
    have hpow : 0 ^ b = 0 := Nat.zero_pow (by omega)
    simp only [↓reduceIte, hpow]
    refine ⟨?_, fun h => by cases h⟩
    intro v hv
    injection hv with h
    exact ⟨h, by omega⟩
  simp only [ha0, ↓reduceIte]
  by_cases ha1 : a = 1
  · subst ha1
    simp only [↓reduceIte, Nat.one_pow]
    split <;> simp_all <;> omega
  simp only [ha1, ↓reduceIte]
  have ha2 : 2 ≤ a := by omega
  by_cases hcb : cap ≤ b
  · simp only [hcb, ↓reduceIte]
    refine ⟨(fun _ h => by cases h), ?_⟩
    intro _
    have h1 : 2 ^ b ≤ a ^ b := Nat.pow_le_pow_left ha2 b
    have h2 : b < 2 ^ b := lt_two_pow b
    omega
  · simp only [hcb, ↓reduceIte]
    split
    · rename_i hlt
      refine ⟨?_, fun h => by cases h⟩
      intro v hv
      injection hv with h
      exact ⟨h, h ▸ hlt⟩
    · rename_i hge
      exact ⟨(fun _ h => by cases h), (fun _ => by omega)⟩

private theorem tetrateNat_zero (h : Nat) :
    tetrateNat 0 h = if h % 2 = 0 then 1 else 0 := by
  induction h with
  | zero => simp [tetrateNat]
  | succ h ih =>
    simp only [tetrateNat, ih]
    by_cases he : h % 2 = 0
    · have ho : (h + 1) % 2 ≠ 0 := by omega
      simp [he, ho]
    · have he' : (h + 1) % 2 = 0 := by omega
      simp [he, he']

private theorem tetrateNat_one (h : Nat) : tetrateNat 1 h = 1 := by
  induction h with
  | zero => simp [tetrateNat]
  | succ h ih => simp [tetrateNat, ih]

private def boundedTetrateGe2 (cap a : Nat) : Nat → Option Nat
  | 0 => if 1 < cap then some 1 else none
  | h' + 1 =>
    match boundedTetrateGe2 cap a h' with
    | none => none
    | some e => boundedPow cap a e

/-- Bounded tetration: returns `some (a ^^ h)` iff `a ^^ h < cap`, else `none`. -/
def boundedTetrate (cap a h : Nat) : Option Nat :=
  if a = 0 then
    let v := if h % 2 = 0 then 1 else 0
    if v < cap then some v else none
  else if a = 1 then
    if 1 < cap then some 1 else none
  else
    boundedTetrateGe2 cap a h

private theorem boundedTetrateGe2_spec (cap a : Nat) (ha2 : 2 ≤ a) :
    ∀ h : Nat,
      (∀ v, boundedTetrateGe2 cap a h = some v → tetrateNat a h = v ∧ v < cap) ∧
      (boundedTetrateGe2 cap a h = none → cap ≤ tetrateNat a h)
  | 0 => by
      unfold boundedTetrateGe2 tetrateNat
      split <;> simp_all <;> omega
  | h' + 1 => by
      have ih := boundedTetrateGe2_spec cap a ha2 h'
      unfold boundedTetrateGe2
      cases hbt : boundedTetrateGe2 cap a h' with
      | none =>
        have hge : cap ≤ tetrateNat a h' := ih.2 hbt
        refine ⟨(fun _ h => by cases h), ?_⟩
        intro _
        simp only [tetrateNat]
        have h1 : 2 ^ tetrateNat a h' ≤ a ^ tetrateNat a h' := Nat.pow_le_pow_left ha2 _
        have h2 : tetrateNat a h' < 2 ^ tetrateNat a h' := lt_two_pow _
        omega
      | some e =>
        have ⟨heq, _⟩ := ih.1 e hbt
        have hbp := boundedPow_spec cap a e
        simp only [tetrateNat, heq]
        exact hbp

private theorem boundedTetrate_spec (cap a h : Nat) :
    (∀ v, boundedTetrate cap a h = some v → tetrateNat a h = v ∧ v < cap) ∧
    (boundedTetrate cap a h = none → cap ≤ tetrateNat a h) := by
  unfold boundedTetrate
  by_cases ha0 : a = 0
  · subst ha0
    simp only [↓reduceIte, tetrateNat_zero]
    split <;> simp_all <;> omega
  · by_cases ha1 : a = 1
    · subst ha1
      simp only [ha0, ↓reduceIte, tetrateNat_one]
      split <;> simp_all <;> omega
    · simp only [ha0, ha1, ↓reduceIte]
      exact boundedTetrateGe2_spec cap a (by omega) h

/-- Exact bounded evaluation of a `SymExpr`: returns `some e.eval` iff `e.eval < cap`, else `none`. -/
def boundedEval (cap : Nat) : SymExpr → Option Nat
  | .lit n => if n < cap then some n else none
  | .add x y =>
      match boundedEval cap x, boundedEval cap y with
      | some a, some b => if a + b < cap then some (a + b) else none
      | _, _ => none
  | .mul x y =>
      if cap = 0 then none
      else
        match boundedEval 1 x with
        | some _ => some 0
        | none =>
          match boundedEval 1 y with
          | some _ => some 0
          | none =>
            match boundedEval cap x, boundedEval cap y with
            | some a, some b => if a * b < cap then some (a * b) else none
            | _, _ => none
  | .pow x y =>
      if cap = 0 then none
      else
        match boundedEval 1 y with
        | some _ => if 1 < cap then some 1 else none
        | none =>
          match boundedEval cap x with
          | none => none
          | some a =>
            if a = 0 then some 0
            else if a = 1 then if 1 < cap then some 1 else none
            else
              match boundedEval cap y with
              | none => none
              | some b => boundedPow cap a b
  | .tetrate a h => boundedTetrate cap a h

/-- Exactness specification of `boundedEval`: returns `some v` iff `e.eval = v < cap`,
    and `none` iff `cap ≤ e.eval`. -/
theorem boundedEval_spec (e : SymExpr) :
    ∀ cap : Nat,
      (∀ v, boundedEval cap e = some v → e.eval = v ∧ v < cap) ∧
      (boundedEval cap e = none → cap ≤ e.eval) := by
  induction e with
  | lit n =>
    intro cap
    unfold boundedEval SymExpr.eval
    split <;> simp_all <;> omega
  | add x y ihx ihy =>
    intro cap
    unfold boundedEval SymExpr.eval
    cases hx : boundedEval cap x with
    | none =>
      have hge := (ihx cap).2 hx
      exact ⟨(fun _ h => by cases h), (fun _ => by omega)⟩
    | some a =>
      have ⟨ha, _⟩ := (ihx cap).1 a hx
      cases hy : boundedEval cap y with
      | none =>
        have hge := (ihy cap).2 hy
        exact ⟨(fun _ h => by cases h), (fun _ => by omega)⟩
      | some b =>
        have ⟨hb, _⟩ := (ihy cap).1 b hy
        rw [ha, hb]
        split <;> simp_all <;> omega
  | mul x y ihx ihy =>
    intro cap
    unfold boundedEval SymExpr.eval
    by_cases hcap : cap = 0
    · subst hcap; simp
    simp only [hcap, ↓reduceIte]
    cases hx0 : boundedEval 1 x with
    | some a0 =>
      have ⟨ha0, hlt0⟩ := (ihx 1).1 a0 hx0
      have hx_zero : x.eval = 0 := by omega
      rw [hx_zero, Nat.zero_mul]
      refine ⟨?_, (fun h => by cases h)⟩
      intro v hv
      injection hv with h
      exact ⟨h, by omega⟩
    | none =>
      have hx_pos : 1 ≤ x.eval := (ihx 1).2 hx0
      cases hy0 : boundedEval 1 y with
      | some b0 =>
        have ⟨hb0, hlt0⟩ := (ihy 1).1 b0 hy0
        have hy_zero : y.eval = 0 := by omega
        rw [hy_zero, Nat.mul_zero]
        refine ⟨?_, (fun h => by cases h)⟩
        intro v hv
        injection hv with h
        exact ⟨h, by omega⟩
      | none =>
        have hy_pos : 1 ≤ y.eval := (ihy 1).2 hy0
        cases hx : boundedEval cap x with
        | none =>
          have hge := (ihx cap).2 hx
          refine ⟨(fun _ h => by cases h), ?_⟩
          intro _
          have : x.eval * 1 ≤ x.eval * y.eval := Nat.mul_le_mul_left x.eval hy_pos
          omega
        | some a =>
          have ⟨ha, _⟩ := (ihx cap).1 a hx
          cases hy : boundedEval cap y with
          | none =>
            have hge := (ihy cap).2 hy
            refine ⟨(fun _ h => by cases h), ?_⟩
            intro _
            have : 1 * y.eval ≤ x.eval * y.eval := Nat.mul_le_mul_right y.eval hx_pos
            omega
          | some b =>
            have ⟨hb, _⟩ := (ihy cap).1 b hy
            rw [ha, hb]
            split <;> simp_all <;> omega
  | pow x y ihx ihy =>
    intro cap
    unfold boundedEval SymExpr.eval
    by_cases hcap : cap = 0
    · subst hcap; simp
    simp only [hcap, ↓reduceIte]
    cases hy0 : boundedEval 1 y with
    | some b0 =>
      have ⟨hb0, hlt0⟩ := (ihy 1).1 b0 hy0
      have hy_zero : y.eval = 0 := by omega
      rw [hy_zero, Nat.pow_zero]
      split <;> simp_all <;> omega
    | none =>
      have hy_pos : 1 ≤ y.eval := (ihy 1).2 hy0
      cases hx : boundedEval cap x with
      | none =>
        have hge := (ihx cap).2 hx
        refine ⟨(fun _ h => by cases h), ?_⟩
        intro _
        have h1 : x.eval ^ 1 ≤ x.eval ^ y.eval := Nat.pow_le_pow_right (by omega) hy_pos
        simp only [Nat.pow_one] at h1
        omega
      | some a =>
        have ⟨ha, _⟩ := (ihx cap).1 a hx
        rw [ha]
        by_cases ha0 : a = 0
        · subst ha0
          have hpow : 0 ^ y.eval = 0 := Nat.zero_pow (by omega)
          simp only [↓reduceIte, hpow]
          refine ⟨?_, (fun h => by cases h)⟩
          intro v hv
          injection hv with h
          exact ⟨h, by omega⟩
        simp only [ha0, ↓reduceIte]
        by_cases ha1 : a = 1
        · subst ha1
          simp only [↓reduceIte, Nat.one_pow]
          split <;> simp_all <;> omega
        simp only [ha1, ↓reduceIte]
        have ha2 : 2 ≤ a := by omega
        cases hy : boundedEval cap y with
        | none =>
          have hge := (ihy cap).2 hy
          refine ⟨(fun _ h => by cases h), ?_⟩
          intro _
          have h1 : 2 ^ y.eval ≤ a ^ y.eval := Nat.pow_le_pow_left ha2 y.eval
          have h2 : y.eval < 2 ^ y.eval := lt_two_pow y.eval
          omega
        | some b =>
          have ⟨hb, _⟩ := (ihy cap).1 b hy
          rw [hb]
          exact boundedPow_spec cap a b
  | tetrate a h =>
    intro cap
    exact boundedTetrate_spec cap a h

/-- Exact modular tetration `a ^^ h mod m` (preserving unreduced `a` on recursive calls!). -/
def tetrateMod (a h m : Nat) : Nat :=
  if hm : m ≤ 1 then 0
  else
    match h with
    | 0 => 1 % m
    | h' + 1 =>
      let phi := totient m
      match boundedTetrate phi a h' with
      | some e => (a % m) ^ e % m
      | none =>
        have : phi < m := totient_lt m (by omega)
        let eMod := tetrateMod a h' phi
        (a % m) ^ (eMod + phi) % m
termination_by m

private theorem tetrateMod_sound :
    ∀ (m a h : Nat), 0 < m → tetrateMod a h m = tetrateNat a h % m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro a h hm
    unfold tetrateMod
    by_cases hm1 : m ≤ 1
    · have hm_eq : m = 1 := by omega
      subst hm_eq; simp [Nat.mod_one]
    simp only [hm1, ↓reduceDIte]
    cases h with
    | zero => simp [tetrateNat]
    | succ h' =>
      dsimp only
      have hphi_pos : 0 < totient m := totient_pos m hm
      have hphi_lt : totient m < m := totient_lt m (by omega)
      cases hbt : boundedTetrate (totient m) a h' with
      | some e =>
        have ⟨heq, _⟩ := (boundedTetrate_spec (totient m) a h').1 e hbt
        simp only [tetrateNat, heq]
        rw [← Nat.pow_mod]
      | none =>
        have hge : totient m ≤ tetrateNat a h' := (boundedTetrate_spec (totient m) a h').2 hbt
        have hrec := ih (totient m) hphi_lt a h' hphi_pos
        simp only [tetrateNat]
        rw [hrec, ← Nat.pow_mod]
        exact (pow_mod_general a (tetrateNat a h') m hm hge).symm

/-- Exact modular evaluation of any `SymExpr` modulo `m > 0` via generalized Euler reduction. -/
def evalMod (e : SymExpr) (m : Nat) : Nat :=
  if m ≤ 1 then 0
  else
    match e with
    | .lit n => n % m
    | .add x y => (evalMod x m + evalMod y m) % m
    | .mul x y => (evalMod x m * evalMod y m) % m
    | .pow x y =>
      let phi := totient m
      match boundedEval phi y with
      | some b => (evalMod x m) ^ b % m
      | none => (evalMod x m) ^ (evalMod y phi + phi) % m
    | .tetrate a h => tetrateMod a h m

/-- Soundness of `evalMod`: for every `SymExpr` and every `m > 0`, `evalMod e m = e.eval % m`. -/
theorem evalMod_sound (e : SymExpr) :
    ∀ m : Nat, 0 < m → evalMod e m = e.eval % m := by
  induction e with
  | lit n =>
    intro m hm
    unfold evalMod SymExpr.eval
    by_cases hm1 : m ≤ 1
    · have : m = 1 := by omega
      subst this; simp [Nat.mod_one]
    · simp [hm1]
  | add x y ihx ihy =>
    intro m hm
    unfold evalMod SymExpr.eval
    by_cases hm1 : m ≤ 1
    · have : m = 1 := by omega
      subst this; simp [Nat.mod_one]
    · simp only [hm1, ↓reduceIte]
      rw [ihx m hm, ihy m hm, ← Nat.add_mod]
  | mul x y ihx ihy =>
    intro m hm
    unfold evalMod SymExpr.eval
    by_cases hm1 : m ≤ 1
    · have : m = 1 := by omega
      subst this; simp [Nat.mod_one]
    · simp only [hm1, ↓reduceIte]
      rw [ihx m hm, ihy m hm, ← Nat.mul_mod]
  | pow x y ihx ihy =>
    intro m hm
    unfold evalMod SymExpr.eval
    by_cases hm1 : m ≤ 1
    · have : m = 1 := by omega
      subst this; simp [Nat.mod_one]
    · simp only [hm1, ↓reduceIte]
      have hphi_pos : 0 < totient m := totient_pos m hm
      cases hbe : boundedEval (totient m) y with
      | some b =>
        have ⟨hb, _⟩ := (boundedEval_spec y (totient m)).1 b hbe
        simp only
        rw [ihx m hm, hb, ← Nat.pow_mod]
      | none =>
        have hge : totient m ≤ y.eval := (boundedEval_spec y (totient m)).2 hbe
        simp only
        rw [ihx m hm, ihy (totient m) hphi_pos, ← Nat.pow_mod]
        exact (pow_mod_general x.eval y.eval m hm hge).symm
  | tetrate a h =>
    intro m hm
    unfold evalMod SymExpr.eval
    by_cases hm1 : m ≤ 1
    · have : m = 1 := by omega
      subst this; simp [Nat.mod_one]
    · simp only [hm1, ↓reduceIte]
      exact tetrateMod_sound m a h hm

end Pimp.SymNat
