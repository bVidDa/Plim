/-!
# Pimp Pure-Beta Church Numeral Operational Semantics (`Pimp.Semantics`)

Machine-checked zero-`sorry`, zero-custom-axiom proofs of the pure-beta (no-eta)
De Bruijn λ-calculus soundness theorems underlying `pimp-eval`'s fast paths:
- `zero_apply_eq_id`: `(num 0) f →* I` (pure-beta: `0 f` reduces to `λx. x`, not `num 1`).
- `id_ne_one`: `I ≠ num 1` (pure-beta honesty without η-conversion).
- `normal_I` and `church_normal`: `I` and every `num n` are in β-normal form.
- `church_apply`: `(num n) f x →* iter n f x` for all `n : Nat` and arbitrary `f, x : Term`.
- `church_add_sound`: `addTerm (num a) (num b) →* num (a + b)` for all `a, b : Nat`.
- `church_mul_sound`: `mulTerm (num a) (num b) →* num (a * b)` for all `a, b : Nat`.
- `church_exp_sound`: `(num n) (num m) →* num (m ^ n)` for all `m, n : Nat` with `0 < n`.
- `repeat_compose_sound`: `(num a) ((num b) f) x →* iter (a * b) f x` for all `a, b : Nat`
  and arbitrary `f, x : Term` (Stage 1 `Repeat(a * b, f)` fusion soundness).
- `nat_const_lam_sound`: `(num n) (λ_. b) →* (λ_. b)` for all `0 < n` and arbitrary `b : Term`
  (pure-beta constant-lambda conditional fast path with zero η-conversion).
-/

namespace Pimp.Semantics

/-- Untyped λ-calculus terms with 0-based De Bruijn indices. -/
inductive Term where
  | var : Nat → Term
  | lam : Term → Term
  | app : Term → Term → Term
  deriving DecidableEq, Repr

open Term

/-- Shift free De Bruijn indices `≥ cut` up by `1`. -/
def lift (cut : Nat) : Term → Term
  | var i => var (if i < cut then i else i + 1)
  | lam b => lam (lift (cut + 1) b)
  | app f a => app (lift cut f) (lift cut a)

/-- Capture-avoiding De Bruijn substitution: replace index `k` with `u` and drop binder `k`. -/
def subst (k : Nat) (u : Term) : Term → Term
  | var i => if i < k then var i else if i = k then u else var (i - 1)
  | lam b => lam (subst (k + 1) (lift 0 u) b)
  | app f a => app (subst k u f) (subst k u a)

/-- One-step full β-reduction (no η-rule). -/
inductive Beta : Term → Term → Prop where
  | root : Beta (app (lam b) a) (subst 0 a b)
  | body : Beta b b' → Beta (lam b) (lam b')
  | left : Beta f f' → Beta (app f a) (app f' a)
  | right : Beta a a' → Beta (app f a) (app f a')

/-- Reflexive-transitive closure of one-step β-reduction. -/
inductive Steps : Term → Term → Prop where
  | refl : Steps t t
  | next : Beta t u → Steps u v → Steps t v

/-- A term is in β-normal form iff no one-step β-reduction applies to it. -/
def Normal (t : Term) : Prop := ¬ ∃ u, Beta t u

theorem Steps.single {t u : Term} (h : Beta t u) : Steps t u :=
  .next h .refl

theorem Steps.trans {t u v : Term} (h1 : Steps t u) (h2 : Steps u v) : Steps t v := by
  induction h1 with
  | refl => exact h2
  | next step _ ih => exact .next step (ih h2)

theorem Steps.context {t u : Term} (h : Steps t u) (C : Term → Term)
    (hc : ∀ {x y}, Beta x y → Beta (C x) (C y)) : Steps (C t) (C u) := by
  induction h with
  | refl => exact .refl
  | next step _ ih => exact .next (hc step) ih

/-- Identity combinator `λx. x`. -/
def I : Term := lam (var 0)

/-- `n`-fold application `f (f (... (f x) ...))`. -/
def iter : Nat → Term → Term → Term
  | 0, _, x => x
  | n + 1, f, x => app f (iter n f x)

/-- Church numeral `λf. λx. f^n x`. -/
def num (n : Nat) : Term := lam (lam (iter n (var 1) (var 0)))

/-- Standard pure-β Church addition `λa. λb. λf. λx. a f (b f x)`. -/
def addTerm : Term :=
  lam (lam (lam (lam (app (app (var 3) (var 1)) (app (app (var 2) (var 1)) (var 0))))))

/-- Standard pure-β Church multiplication `λa. λb. λf. a (b f)`. -/
def mulTerm : Term :=
  lam (lam (lam (app (var 2) (app (var 1) (var 0)))))

theorem lift_iter (n d : Nat) (f x : Term) :
    lift d (iter n f x) = iter n (lift d f) (lift d x) := by
  induction n with
  | zero => rfl
  | succ _ ih => rw [iter, lift, ih, iter]

theorem subst_iter (n d : Nat) (a f x : Term) :
    subst d a (iter n f x) = iter n (subst d a f) (subst d a x) := by
  induction n with
  | zero => rfl
  | succ _ ih => rw [iter, subst, ih, iter]

theorem iter_add (m n : Nat) (f x : Term) :
    iter (m + n) f x = iter n f (iter m f x) := by
  induction n with
  | zero => rfl
  | succ _ ih => rw [Nat.add_succ, iter, ih, iter]

theorem subst_lift (k : Nat) (u t : Term) :
    subst k u (lift k t) = t := by
  induction t generalizing k u with
  | var i =>
    rw [lift]
    by_cases h : i < k
    · rw [ite_eq_left h, subst, ite_eq_left h]
    · have hle : k ≤ i := Nat.le_of_not_lt h
      have h1 : ¬ (i + 1 < k) := Nat.not_lt_of_ge (Nat.le_succ_of_le hle)
      have h2 : i + 1 ≠ k := Nat.ne_of_gt (Nat.lt_succ_of_le hle)
      rw [ite_eq_right h, subst, ite_eq_right h1, ite_eq_right h2]
      rfl
  | lam b ih =>
    rw [lift, subst, ih]
  | app f a ihf iha =>
    rw [lift, subst, ihf, iha]

theorem lift_num (n d : Nat) : lift d (num n) = num n := by
  unfold num
  rw [lift, lift, lift_iter]
  have h1 : lift (d + 2) (var 1) = var 1 := by
    rw [lift, ite_eq_left (Nat.succ_lt_succ (Nat.zero_lt_succ d))]
  have h0 : lift (d + 2) (var 0) = var 0 := by
    rw [lift, ite_eq_left (Nat.zero_lt_succ (d + 1))]
  rw [h1, h0]

theorem subst_num (n d : Nat) (u : Term) : subst d u (num n) = num n := by
  unfold num
  rw [subst, subst, subst_iter]
  have h1 : subst (d + 2) (lift 0 (lift 0 u)) (var 1) = var 1 := by
    rw [subst, ite_eq_left (Nat.succ_lt_succ (Nat.zero_lt_succ d))]
  have h0 : subst (d + 2) (lift 0 (lift 0 u)) (var 0) = var 0 := by
    rw [subst, ite_eq_left (Nat.zero_lt_succ (d + 1))]
  rw [h1, h0]

/-- One-argument Church application: `(num n) f →* λx. (lift 0 f)^n x`. -/
theorem apply_num (n : Nat) (f : Term) :
    Steps (app (num n) f) (lam (iter n (lift 0 f) (var 0))) := by
  apply Steps.next Beta.root
  rw [subst, subst_iter]
  exact .refl

/-- Exact pure-β zero application: `(num 0) f →* I`. -/
theorem zero_apply_eq_id (f : Term) : Steps (app (num 0) f) I :=
  apply_num 0 f

/-- Pure-β honesty without η-conversion: `I` (`λx. x`) is syntactically distinct from `num 1`. -/
theorem id_ne_one : I ≠ num 1 := by
  intro h
  cases h

/-- The identity combinator `I` is in β-normal form. -/
theorem normal_I : Normal I := by
  rintro ⟨_, s⟩
  cases s with
  | body p => cases p

/-- Every Church numeral `num n` is in β-normal form. -/
theorem church_normal (n : Nat) : Normal (num n) := by
  have hb : Normal (iter n (var 1) (var 0)) := by
    induction n with
    | zero =>
      rintro ⟨_, s⟩
      cases s
    | succ _ ih =>
      rintro ⟨_, s⟩
      cases s with
      | left p => cases p
      | right p => exact ih ⟨_, p⟩
  rintro ⟨_, s⟩
  cases s with
  | body p =>
    cases p with
    | body q => exact hb ⟨_, q⟩

/-- Exact two-argument Church numeral application: `(num n) f x →* iter n f x`. -/
theorem church_apply (n : Nat) (f x : Term) :
    Steps (app (app (num n) f) x) (iter n f x) := by
  refine ((apply_num n f).context (fun t => app t x) Beta.left).trans ?_
  apply Steps.next Beta.root
  rw [subst_iter, subst_lift]
  exact .refl

/-- Iterating `λz. (lift 0 f)^b z` `a` times starting from `x` reduces to `iter (a * b) f x`. -/
theorem iter_lam_iter (a b : Nat) (f x : Term) :
    Steps (iter a (lam (iter b (lift 0 f) (var 0))) x) (iter (a * b) f x) := by
  induction a with
  | zero =>
    rw [Nat.zero_mul]
    exact .refl
  | succ n ih =>
    rw [iter, Nat.succ_mul, iter_add]
    refine (ih.context (app _) Beta.right).trans ?_
    apply Steps.next Beta.root
    rw [subst_iter, subst_lift]
    exact .refl

/-- Exact pure-β soundness of Church addition: `addTerm (num a) (num b) →* num (a + b)`. -/
theorem church_add_sound (a b : Nat) :
    Steps (app (app addTerm (num a)) (num b)) (num (a + b)) := by
  have h1 : Beta (app (app addTerm (num a)) (num b))
      (app (lam (lam (lam (app (app (num a) (var 1)) (app (app (var 2) (var 1)) (var 0)))))) (num b)) := by
    apply Beta.left
    have heq : subst 0 (num a)
        (lam (lam (lam (app (app (var 3) (var 1)) (app (app (var 2) (var 1)) (var 0)))))) =
        lam (lam (lam (app (app (num a) (var 1)) (app (app (var 2) (var 1)) (var 0))))) := by
      rw [subst, lift_num, subst, lift_num, subst, lift_num]
      rfl
    rw [← heq]
    exact Beta.root
  have h2 : Beta
      (app (lam (lam (lam (app (app (num a) (var 1)) (app (app (var 2) (var 1)) (var 0)))))) (num b))
      (lam (lam (app (app (num a) (var 1)) (app (app (num b) (var 1)) (var 0))))) := by
    have heq : subst 0 (num b)
        (lam (lam (app (app (num a) (var 1)) (app (app (var 2) (var 1)) (var 0))))) =
        lam (lam (app (app (num a) (var 1)) (app (app (num b) (var 1)) (var 0)))) := by
      rw [subst, lift_num, subst, lift_num, subst, subst, subst_num]
      rfl
    rw [← heq]
    exact Beta.root
  refine Steps.next h1 (Steps.next h2 ?_)
  have hinner : Steps
      (app (app (num a) (var 1)) (app (app (num b) (var 1)) (var 0)))
      (iter (a + b) (var 1) (var 0)) := by
    refine ((church_apply b (var 1) (var 0)).context (app (app (num a) (var 1))) Beta.right).trans ?_
    refine (church_apply a (var 1) (iter b (var 1) (var 0))).trans ?_
    rw [← iter_add, Nat.add_comm]
    exact .refl
  exact (hinner.context lam Beta.body).context lam Beta.body

/-- Exact pure-β soundness of Church multiplication: `mulTerm (num a) (num b) →* num (a * b)`. -/
theorem church_mul_sound (a b : Nat) :
    Steps (app (app mulTerm (num a)) (num b)) (num (a * b)) := by
  have h1 : Beta (app (app mulTerm (num a)) (num b))
      (app (lam (lam (app (num a) (app (var 1) (var 0))))) (num b)) := by
    apply Beta.left
    have heq : subst 0 (num a) (lam (lam (app (var 2) (app (var 1) (var 0))))) =
        lam (lam (app (num a) (app (var 1) (var 0)))) := by
      rw [subst, lift_num, subst, lift_num]
      rfl
    rw [← heq]
    exact Beta.root
  have h2 : Beta
      (app (lam (lam (app (num a) (app (var 1) (var 0))))) (num b))
      (lam (app (num a) (app (num b) (var 0)))) := by
    have heq : subst 0 (num b) (lam (app (num a) (app (var 1) (var 0)))) =
        lam (app (num a) (app (num b) (var 0))) := by
      rw [subst, lift_num, subst, subst_num]
      rfl
    rw [← heq]
    exact Beta.root
  refine Steps.next h1 (Steps.next h2 ?_)
  have hbody : Steps (app (num a) (app (num b) (var 0)))
      (lam (iter (a * b) (var 1) (var 0))) := by
    refine ((apply_num b (var 0)).context (app (num a)) Beta.right).trans ?_
    refine (apply_num a _).trans ?_
    have hlift : lift 0 (lam (iter b (lift 0 (var 0)) (var 0))) =
        lam (iter b (lift 0 (var 1)) (var 0)) := by
      change lam (lift 1 (iter b (var 1) (var 0))) = _
      rw [lift_iter]
      rfl
    rw [hlift]
    exact (iter_lam_iter a b (var 1) (var 0)).context lam Beta.body
  exact hbody.context lam Beta.body

private theorem powers (m n : Nat) (hn : 0 < n) :
    Steps (iter n (num m) (var 0)) (lam (iter (m ^ n) (var 1) (var 0))) := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    cases n with
    | zero =>
      rw [Nat.pow_one]
      exact apply_num m (var 0)
    | succ k =>
      rw [iter, Nat.pow_succ, Nat.mul_comm]
      refine ((ih (Nat.succ_pos k)).context (app (num m)) Beta.right).trans ?_
      refine (apply_num m _).trans ?_
      have hlift : lift 0 (lam (iter (m ^ (k + 1)) (var 1) (var 0))) =
          lam (iter (m ^ (k + 1)) (lift 0 (var 1)) (var 0)) := by
        change lam (lift 1 (iter (m ^ (k + 1)) (var 1) (var 0))) = _
        rw [lift_iter]
        rfl
      rw [hlift]
      exact (iter_lam_iter m (m ^ (k + 1)) (var 1) (var 0)).context lam Beta.body

/-- Exact pure-β soundness of Church exponentiation `(num n) (num m) →* num (m ^ n)` for `0 < n`
    (covering `m = 0`, `m = 1`, `n = 1`, and `m ≥ 2` without η-conversion). -/
theorem church_exp_sound (m n : Nat) (hn : 0 < n) :
    Steps (app (num n) (num m)) (num (m ^ n)) := by
  refine (apply_num n (num m)).trans ?_
  rw [lift_num]
  exact (powers m n hn).context lam Beta.body

theorem lift_lift (d c : Nat) (h : d ≤ c) (t : Term) :
    lift (c + 1) (lift d t) = lift d (lift c t) := by
  induction t generalizing d c with
  | var i =>
    by_cases hid : i < d
    · have hic : i < c := Nat.lt_of_lt_of_le hid h
      have hic1 : i < c + 1 := Nat.lt_succ_of_lt hic
      simp only [lift, ite_eq_left hid, ite_eq_left hic, ite_eq_left hic1]
    · by_cases hic : i < c
      · have hi1c1 : i + 1 < c + 1 := Nat.succ_lt_succ hic
        simp only [lift, ite_eq_right hid, ite_eq_left hic, ite_eq_left hi1c1]
      · have hle : c ≤ i := Nat.le_of_not_lt hic
        have hi1c1 : ¬ (i + 1 < c + 1) := Nat.not_lt_of_ge (Nat.succ_le_succ hle)
        have hi1d : ¬ (i + 1 < d) := Nat.not_lt_of_ge (Nat.le_succ_of_le (Nat.le_trans h hle))
        simp only [lift, ite_eq_right hid, ite_eq_right hic, ite_eq_right hi1c1, ite_eq_right hi1d]
  | lam b ih =>
    rw [lift, lift, lift, lift, ih (d + 1) (c + 1) (Nat.succ_le_succ h)]
  | app f a ihf iha =>
    rw [lift, lift, lift, lift, ihf d c h, iha d c h]

/-- Stage 1 `Repeat(a * b, f)` fusion soundness in pure-β:
    `(num a) ((num b) f) x →* iter (a * b) f x` for all `a, b : Nat` and arbitrary `f, x : Term`. -/
theorem repeat_compose_sound (a b : Nat) (f x : Term) :
    Steps (app (app (num a) (app (num b) f)) x) (iter (a * b) f x) := by
  refine ((apply_num b f).context (fun t => app (app (num a) t) x)
    (fun h => Beta.left (Beta.right h))).trans ?_
  refine (church_apply a (lam (iter b (lift 0 f) (var 0))) x).trans ?_
  exact iter_lam_iter a b f x

/-- Pure-β constant-lambda conditional fast-path soundness (zero η-conversion):
    `(num n) (λ_. b) →* (λ_. b)` for all `n > 0` and arbitrary `b : Term`. -/
theorem nat_const_lam_sound (n : Nat) (hn : 0 < n) (b : Term) :
    Steps (app (num n) (lam (lift 0 b))) (lam (lift 0 b)) := by
  cases n with
  | zero => contradiction
  | succ k =>
    refine (apply_num (k + 1) (lam (lift 0 b))).trans ?_
    rw [iter, lift, lift_lift 0 0 (Nat.le_refl 0) b]
    apply Steps.next (Beta.body Beta.root)
    rw [subst_lift]
    exact .refl

end Pimp.Semantics
