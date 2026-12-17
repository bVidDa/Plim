import Pimp.Semantics
import Pimp.SymNat

/-!
# Pimp Pure-Beta DAG Fusion & Total Church Tetration Soundness (`Pimp.DagFusion`)

Machine-checked zero-`sorry`, zero-Mathlib, zero-custom-axiom pure-β (ZERO η!) proofs
reusing `Pimp.Semantics` and `Pimp.SymNat`:
- `eta_num_beta`: `λx. (num m) x →* num m` purely via β-reduction (zero η!).
- `nat_eta_nat_sound`: `(num n) (λx. (num m) x) →* num (m ^ n)` for `0 < n`.
- `repeat_k_sound`: `(num k) K a →* λ^k. (liftN k 0 a)` (Repeat-K fusion).
- `kleene_pred_iter_general`: generalized Kleene predecessor iterator on arbitrary `f, x : Term`.
- `kleene_pred_apply_general`: generalized Kleene predecessor application `((num n) (kleeneStep f) (λ_. x)) I →* iter (n - 1) f x`.
- `tetrate_church_sound`: standard Church tetration `(λa h. h (λe. e a) 1) (num a) (num h) →* num (tetrateNat a h)` for `0 < a`.
- `tetrate_church_total_sound`: total pure-β Church tetration `(λa h. h (λe f x. e a f x) 1) (num a) (num h) →* num (tetrateNat a h)`
  for ALL `a, h : Nat` (including `a = 0`!).
-/

namespace Pimp.DagFusion

open Pimp.Semantics
open Pimp.Semantics.Term
open Pimp.SymNat

/-! ## Pure-β Eta-Expanded Numeral Collapse & Exponentiation -/

/-- **Theorem 1 (`eta_num_beta`)**: Pure-β (zero η!) collapse of an η-expanded Church numeral:
    `λx. (num m) x →* num m` for all `m : Nat`. -/
theorem eta_num_beta (m : Nat) :
    Steps (lam (app (num m) (var 0))) (num m) :=
  (apply_num m (var 0)).context lam Beta.body

/-- **Theorem 2 (`nat_eta_nat_sound`)**: Pure-β exponentiation with an η-expanded base numeral:
    `(num n) (λx. (num m) x) →* num (m ^ n)` for all `m, n : Nat` with `0 < n`. -/
theorem nat_eta_nat_sound (m n : Nat) (hn : 0 < n) :
    Steps (app (num n) (lam (app (num m) (var 0)))) (num (m ^ n)) :=
  ((eta_num_beta m).context (app (num n)) Beta.right).trans (church_exp_sound m n hn)

/-! ## Pure-β Repeat-K Combinator Fusion -/

/-- Constant combinator `K = λx. λy. x` (De Bruijn `λ. λ. 1`). -/
def KTerm : Term := lam (lam (var 1))

/-- Wrap a term in `k` leading λ-abstractions. -/
def wrapLamsTerm : Nat → Term → Term
  | 0, t => t
  | k + 1, t => lam (wrapLamsTerm k t)

/-- Shift free De Bruijn indices `≥ c` up by `k`. -/
def liftN : Nat → Nat → Term → Term
  | 0, _, t => t
  | k + 1, c, t => lift c (liftN k c t)

private theorem lift_wrapLamsTerm (k c : Nat) (t : Term) :
    lift c (wrapLamsTerm k t) = wrapLamsTerm k (lift (c + k) t) := by
  induction k generalizing c with
  | zero => simp [wrapLamsTerm]
  | succ k ih =>
    simp only [wrapLamsTerm, lift]
    rw [ih (c + 1)]
    have h : c + 1 + k = c + (k + 1) := by omega
    rw [h]

private theorem lift_liftN (k c : Nat) (t : Term) :
    lift (c + k) (liftN k c t) = liftN (k + 1) c t := by
  induction k with
  | zero => simp [liftN]
  | succ k ih =>
    simp only [liftN]
    have h1 : c + (k + 1) = (c + k) + 1 := by omega
    rw [h1, lift_lift c (c + k) (by omega), ih]
    rfl

private theorem iter_k_sound (k : Nat) (a : Term) :
    Steps (iter k KTerm a) (wrapLamsTerm k (liftN k 0 a)) := by
  induction k with
  | zero => exact .refl
  | succ k ih =>
    rw [iter]
    refine (ih.context (app KTerm) Beta.right).trans ?_
    apply Steps.next Beta.root
    have hsub : subst 0 (wrapLamsTerm k (liftN k 0 a)) (lam (var 1)) =
        lam (lift 0 (wrapLamsTerm k (liftN k 0 a))) := by
      simp [subst]
    rw [hsub, lift_wrapLamsTerm, lift_liftN]
    exact .refl

/-- **Theorem 3 (`repeat_k_sound`)**: Pure-β Repeat-K fusion:
    `(num k) K a →* λ^k. (liftN k 0 a)` for all `k : Nat` and arbitrary `a : Term`. -/
theorem repeat_k_sound (k : Nat) (a : Term) :
    Steps (app (app (num k) KTerm) a) (wrapLamsTerm k (liftN k 0 a)) :=
  (church_apply k KTerm a).trans (iter_k_sound k a)

/-! ## Generalized Pure-β Kleene Predecessor Iterator -/

/-- Generalized Kleene predecessor step `λg. λh. h (g f)` for an arbitrary term `f`. -/
def kleeneStep (f : Term) : Term :=
  lam (lam (app (var 0) (app (var 1) (lift 0 (lift 0 f)))))

private theorem lift_lift0 (t : Term) : lift 1 (lift 0 t) = lift 0 (lift 0 t) :=
  lift_lift 0 0 (Nat.le_refl 0) t

private theorem subst1_lift0_lift0 (u t : Term) :
    subst 1 u (lift 0 (lift 0 t)) = lift 0 t := by
  rw [← lift_lift0, subst_lift]

/-- **Theorem 4 (`kleene_pred_iter_general`)**: Generalized Kleene predecessor iteration on
    arbitrary terms `f, x : Term`:
    `iter (k + 1) (kleeneStep f) (λ_. x) →* λh. h ((lift 0 f)^k (lift 0 x))`. -/
theorem kleene_pred_iter_general (k : Nat) (f x : Term) :
    Steps (iter (k + 1) (kleeneStep f) (lam (lift 0 x)))
          (lam (app (var 0) (iter k (lift 0 f) (lift 0 x)))) := by
  induction k with
  | zero =>
    change Steps (app (kleeneStep f) (lam (lift 0 x))) (lam (app (var 0) (lift 0 x)))
    have h1 : Beta (app (kleeneStep f) (lam (lift 0 x)))
        (lam (app (var 0) (app (lam (lift 0 (lift 0 x))) (lift 0 f)))) := by
      have heq : subst 0 (lam (lift 0 x))
          (lam (app (var 0) (app (var 1) (lift 0 (lift 0 f))))) =
          lam (app (var 0) (app (lam (lift 0 (lift 0 x))) (lift 0 f))) := by
        simp only [subst, Nat.zero_add, subst1_lift0_lift0]
        change lam (app (var 0) (app (lam (lift 1 (lift 0 x))) (lift 0 f))) = _
        rw [lift_lift0]
      rw [← heq]
      exact Beta.root
    apply Steps.next h1
    apply Steps.next (Beta.body (Beta.right Beta.root))
    rw [subst_lift]
    exact .refl
  | succ m ih =>
    rw [iter]
    refine (ih.context (app (kleeneStep f)) Beta.right).trans ?_
    let g := lam (app (var 0) (iter m (lift 0 f) (lift 0 x)))
    have hlift_g : lift 0 g = lam (app (var 0) (iter m (lift 0 (lift 0 f)) (lift 0 (lift 0 x)))) := by
      change lam (app (lift 1 (var 0)) (lift 1 (iter m (lift 0 f) (lift 0 x)))) = _
      rw [lift_iter, lift_lift0, lift_lift0]
      rfl
    have h1 : Beta (app (kleeneStep f) g)
        (lam (app (var 0)
          (app (lam (app (var 0) (iter m (lift 0 (lift 0 f)) (lift 0 (lift 0 x))))) (lift 0 f)))) := by
      have heq : subst 0 g (lam (app (var 0) (app (var 1) (lift 0 (lift 0 f))))) =
          lam (app (var 0)
            (app (lam (app (var 0) (iter m (lift 0 (lift 0 f)) (lift 0 (lift 0 x))))) (lift 0 f))) := by
        simp only [subst, Nat.zero_add, hlift_g, subst1_lift0_lift0]
        rfl
      rw [← heq]
      exact Beta.root
    apply Steps.next h1
    have h2 : Beta
        (lam (app (var 0)
          (app (lam (app (var 0) (iter m (lift 0 (lift 0 f)) (lift 0 (lift 0 x))))) (lift 0 f))))
        (lam (app (var 0) (iter (m + 1) (lift 0 f) (lift 0 x)))) := by
      apply Beta.body
      apply Beta.right
      have heq : subst 0 (lift 0 f)
          (app (var 0) (iter m (lift 0 (lift 0 f)) (lift 0 (lift 0 x)))) =
          iter (m + 1) (lift 0 f) (lift 0 x) := by
        rw [subst, subst_iter, subst_lift, subst_lift]
        rfl
      rw [← heq]
      exact Beta.root
    exact Steps.single h2

/-- **Theorem 5 (`kleene_pred_apply_general`)**: Generalized pure-β Kleene predecessor application
    on arbitrary terms `f, x : Term`:
    `((num n) (kleeneStep f) (λ_. x)) I →* iter (n - 1) f x`. -/
theorem kleene_pred_apply_general (n : Nat) (f x : Term) :
    Steps (app (app (app (num n) (kleeneStep f)) (lam (lift 0 x))) I)
          (iter (n - 1) f x) := by
  refine ((church_apply n (kleeneStep f) (lam (lift 0 x))).context
    (fun t => app t I) Beta.left).trans ?_
  cases n with
  | zero =>
    change Steps (app (lam (lift 0 x)) I) x
    apply Steps.next Beta.root
    rw [subst_lift]
    exact .refl
  | succ k =>
    change Steps (app (iter (k + 1) (kleeneStep f) (lam (lift 0 x))) I) (iter k f x)
    refine ((kleene_pred_iter_general k f x).context (fun t => app t I) Beta.left).trans ?_
    have h1 : Beta (app (lam (app (var 0) (iter k (lift 0 f) (lift 0 x)))) I)
        (app I (iter k f x)) := by
      have heq : subst 0 I (app (var 0) (iter k (lift 0 f) (lift 0 x))) =
          app I (iter k f x) := by
        rw [subst, subst_iter, subst_lift, subst_lift]
        rfl
      rw [← heq]
      exact Beta.root
    apply Steps.next h1
    exact Steps.single Beta.root

/-! ## Pure-β Church Tetration (`0 < a`) & Total Church Tetration (ALL `a, h`) -/

/-- Standard Church tetration combinator `λa. λh. h (λe. e a) 1`. -/
def tetrateTerm : Term :=
  lam (lam (app (app (var 0) (lam (app (var 0) (var 2)))) (num 1)))

/-- Total pure-β Church tetration combinator `λa. λh. h (λe. λf. λx. e a f x) 1`
    (handles `a = 0` with zero η-conversion by β-reifying `I` back to `num 1`!). -/
def tetrateTotalTerm : Term :=
  lam (lam (app (app (var 0)
    (lam (lam (lam (app (app (app (var 2) (var 4)) (var 1)) (var 0)))))) (num 1)))

private theorem tetrateNat_pos (a : Nat) (ha : 0 < a) : ∀ h : Nat, 0 < tetrateNat a h
  | 0 => by simp [tetrateNat]
  | h + 1 => Nat.pow_pos ha

private theorem church_exp_total_step (a n : Nat) :
    Steps (app (lam (lam (lam (app (app (app (var 2) (num a)) (var 1)) (var 0))))) (num n))
          (num (a ^ n)) := by
  have h1 : Beta
      (app (lam (lam (lam (app (app (app (var 2) (num a)) (var 1)) (var 0))))) (num n))
      (lam (lam (app (app (app (num n) (num a)) (var 1)) (var 0)))) := by
    have heq : subst 0 (num n)
        (lam (lam (app (app (app (var 2) (num a)) (var 1)) (var 0)))) =
        lam (lam (app (app (app (num n) (num a)) (var 1)) (var 0))) := by
      simp only [subst, lift_num, subst_num]
      rfl
    rw [← heq]
    exact Beta.root
  apply Steps.next h1
  cases n with
  | zero =>
    rw [Nat.pow_zero]
    have hinner : Steps (app (app (app (num 0) (num a)) (var 1)) (var 0))
        (iter 1 (var 1) (var 0)) := by
      refine ((zero_apply_eq_id (num a)).context
        (fun t => app (app t (var 1)) (var 0))
        (fun h => Beta.left (Beta.left h))).trans ?_
      exact Steps.single (Beta.left Beta.root)
    exact (hinner.context lam Beta.body).context lam Beta.body
  | succ k =>
    have hinner : Steps (app (app (app (num (k + 1)) (num a)) (var 1)) (var 0))
        (iter (a ^ (k + 1)) (var 1) (var 0)) := by
      refine ((church_exp_sound a (k + 1) (Nat.succ_pos k)).context
        (fun t => app (app t (var 1)) (var 0))
        (fun h => Beta.left (Beta.left h))).trans ?_
      exact church_apply (a ^ (k + 1)) (var 1) (var 0)
    exact (hinner.context lam Beta.body).context lam Beta.body

/-- **Theorem 6 (`tetrate_church_sound`)**: Pure-β soundness of standard Church tetration
    `tetrateTerm (num a) (num h) →* num (tetrateNat a h)` for all positive bases `0 < a`. -/
theorem tetrate_church_sound (a h : Nat) (ha : 0 < a) :
    Steps (app (app tetrateTerm (num a)) (num h)) (num (tetrateNat a h)) := by
  let stepA := lam (app (var 0) (num a))
  have h1 : Beta (app (app tetrateTerm (num a)) (num h))
      (app (lam (app (app (var 0) stepA) (num 1))) (num h)) := by
    apply Beta.left
    have heq : subst 0 (num a)
        (lam (app (app (var 0) (lam (app (var 0) (var 2)))) (num 1))) =
        lam (app (app (var 0) stepA) (num 1)) := by
      simp only [subst, lift_num, subst_num, stepA]
      rfl
    rw [← heq]
    exact Beta.root
  have h2 : Beta (app (lam (app (app (var 0) stepA) (num 1))) (num h))
      (app (app (num h) stepA) (num 1)) := by
    have heq : subst 0 (num h) (app (app (var 0) stepA) (num 1)) =
        app (app (num h) stepA) (num 1) := by
      simp only [subst, lift_num, subst_num, stepA]
      rfl
    rw [← heq]
    exact Beta.root
  refine Steps.next h1 (Steps.next h2 ((church_apply h stepA (num 1)).trans ?_))
  clear h1 h2
  induction h with
  | zero => exact .refl
  | succ k ih =>
    rw [iter]
    refine (ih.context (app stepA) Beta.right).trans ?_
    have hstep : Beta (app stepA (num (tetrateNat a k)))
        (app (num (tetrateNat a k)) (num a)) := by
      have heq : subst 0 (num (tetrateNat a k)) (app (var 0) (num a)) =
          app (num (tetrateNat a k)) (num a) := by
        simp only [subst, subst_num]
        rfl
      rw [← heq]
      exact Beta.root
    exact Steps.next hstep (church_exp_sound a (tetrateNat a k) (tetrateNat_pos a ha k))

/-- **Theorem 7 (`tetrate_church_total_sound`)**: Total pure-β (ZERO η!) soundness of
    `tetrateTotalTerm = λa. λh. h (λe. λf. λx. e a f x) 1`:
    `tetrateTotalTerm (num a) (num h) →* num (tetrateNat a h)` for ALL `a, h : Nat`
    (including `a = 0`!). -/
theorem tetrate_church_total_sound (a h : Nat) :
    Steps (app (app tetrateTotalTerm (num a)) (num h)) (num (tetrateNat a h)) := by
  let stepA := lam (lam (lam (app (app (app (var 2) (num a)) (var 1)) (var 0))))
  have h1 : Beta (app (app tetrateTotalTerm (num a)) (num h))
      (app (lam (app (app (var 0) stepA) (num 1))) (num h)) := by
    apply Beta.left
    have heq : subst 0 (num a)
        (lam (app (app (var 0)
          (lam (lam (lam (app (app (app (var 2) (var 4)) (var 1)) (var 0)))))) (num 1))) =
        lam (app (app (var 0) stepA) (num 1)) := by
      simp only [subst, lift_num, subst_num, stepA]
      rfl
    rw [← heq]
    exact Beta.root
  have h2 : Beta (app (lam (app (app (var 0) stepA) (num 1))) (num h))
      (app (app (num h) stepA) (num 1)) := by
    have heq : subst 0 (num h) (app (app (var 0) stepA) (num 1)) =
        app (app (num h) stepA) (num 1) := by
      simp only [subst, lift_num, subst_num, stepA]
      rfl
    rw [← heq]
    exact Beta.root
  refine Steps.next h1 (Steps.next h2 ((church_apply h stepA (num 1)).trans ?_))
  clear h1 h2
  induction h with
  | zero => exact .refl
  | succ k ih =>
    rw [iter]
    refine (ih.context (app stepA) Beta.right).trans ?_
    exact church_exp_total_step a (tetrateNat a k)

end Pimp.DagFusion
