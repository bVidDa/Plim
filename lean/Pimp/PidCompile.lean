import Pimp.Semantics

/-!
# Pimp Canonical `PID → LID` Pure-Beta Compiler Soundness (`Pimp.PidCompile`)

Machine-checked zero-`sorry`, zero-custom-axiom soundness proofs for the pure-β (no-η)
Church combinators and CPS PID compilation emitted by Pimp's canonical `PID → LID` compiler:
- `church_succ_sound`: `succTerm (num n) →* num (n + 1)`.
- `church_is_pos_zero`, `church_is_pos_succ`: `isPosTerm (num 0) →* falseTerm`,
  `isPosTerm (num (n + 1)) →* trueTerm`.
- `church_and_sound`: `andTerm (encode p) (encode q) →* encode (p && q)`.
- `church_pred_sound`: Kleene 11-node pure-β predecessor `predTerm (num n) →* num (n - 1)`.
- `church_sub_sound`: `subTerm (num a) (num b) →* num (a - b)`.
- `delta_min_identities`: saturating-subtraction / `min` transfer identities for PID `(i|j|k)`.
- `church_tuple3_select`: 3-tuple CPS continuation selector `(tuple3 a b c) (λx y z. z) →* c`.
- `blind_add_pid_sound`: canonical 3-register `$add` PID `(0||2); (1||2)` CPS soundness.
- `blind_call_unguarded_sound`: unguarded bounded call `(num t) step s →* iter t step s`.
-/

namespace Pimp.PidCompile

open Pimp.Semantics
open Pimp.Semantics.Term

/-- Pure-β Church successor `λn. λf. λx. f (n f x)`. -/
def succTerm : Term :=
  lam (lam (lam (app (var 1) (app (app (var 2) (var 1)) (var 0)))))

/-- Pure-β Church boolean true `λt. λf. t`. -/
def trueTerm : Term :=
  lam (lam (var 1))

/-- Pure-β Church boolean false `λt. λf. f`. -/
def falseTerm : Term :=
  lam (lam (var 0))

/-- Pure-β positivity test `λn. n (λ_. true) false`. -/
def isPosTerm : Term :=
  lam (app (app (var 0) (lam trueTerm)) falseTerm)

/-- Pure-β Church conjunction `λp. λq. p q false`. -/
def andTerm : Term :=
  lam (lam (app (app (var 1) (var 0)) falseTerm))

/-- Kleene 11-node pure-β predecessor `λn. λf. λx. n (λg. λh. h (g f)) (λu. x) (λu. u)`. -/
def predTerm : Term :=
  lam (lam (lam (app (app (app (var 2)
    (lam (lam (app (var 0) (app (var 1) (var 3))))))
    (lam (var 1)))
    (lam (var 0)))))

/-- Pure-β saturating subtraction `λa. λb. b pred a`. -/
def subTerm : Term :=
  lam (lam (app (app (var 0) predTerm) (var 1)))

/-- Pure-β Church CPS 3-tuple `λk. k a b c` (lifting `a, b, c` by 1 above cutoff 0). -/
def tuple3 (a b c : Term) : Term :=
  lam (app (app (app (var 0) (lift 0 a)) (lift 0 b)) (lift 0 c))

/-- Canonical 3-register `$add` PID `(0||2); (1||2)` compiled to pure-β Church CPS:
    `λr0. λr1. λr2. λk. k 0 0 (λf. λx. r2 f (r0 f (r1 f x)))`. -/
def blindAddPid : Term :=
  lam (lam (lam (lam
    (app (app (app (var 0) (num 0)) (num 0))
      (lam (lam (app (app (var 3) (var 1))
        (app (app (var 5) (var 1)) (app (app (var 4) (var 1)) (var 0))))))))))

private theorem lift_true (d : Nat) : lift d trueTerm = trueTerm := by
  unfold trueTerm
  rw [lift, lift, lift, ite_eq_left (by omega)]

private theorem subst_true (d : Nat) (u : Term) : subst d u trueTerm = trueTerm := by
  unfold trueTerm
  rw [subst, subst, subst, ite_eq_left (by omega)]

private theorem lift_false (d : Nat) : lift d falseTerm = falseTerm := by
  unfold falseTerm
  rw [lift, lift, lift, ite_eq_left (by omega)]

private theorem subst_false (d : Nat) (u : Term) : subst d u falseTerm = falseTerm := by
  unfold falseTerm
  rw [subst, subst, subst, ite_eq_left (by omega)]

private theorem lift_pred (d : Nat) : lift d predTerm = predTerm := by
  unfold predTerm
  simp only [lift, ite_eq_left (show 2 < d + 3 by omega),
    ite_eq_left (show 0 < d + 5 by omega),
    ite_eq_left (show 1 < d + 5 by omega),
    ite_eq_left (show 3 < d + 5 by omega),
    ite_eq_left (show 1 < d + 4 by omega),
    ite_eq_left (show 0 < d + 4 by omega)]

private theorem subst_pred (d : Nat) (u : Term) : subst d u predTerm = predTerm := by
  unfold predTerm
  simp only [subst, ite_eq_left (show 2 < d + 3 by omega),
    ite_eq_left (show 0 < d + 5 by omega),
    ite_eq_left (show 1 < d + 5 by omega),
    ite_eq_left (show 3 < d + 5 by omega),
    ite_eq_left (show 1 < d + 4 by omega),
    ite_eq_left (show 0 < d + 4 by omega)]

/-- Exact pure-β soundness of Church successor: `succTerm (num n) →* num (n + 1)`. -/
theorem church_succ_sound (n : Nat) :
    Steps (app succTerm (num n)) (num (n + 1)) := by
  have h1 : Beta (app succTerm (num n))
      (lam (lam (app (var 1) (app (app (num n) (var 1)) (var 0))))) := by
    have heq : subst 0 (num n)
        (lam (lam (app (var 1) (app (app (var 2) (var 1)) (var 0))))) =
        lam (lam (app (var 1) (app (app (num n) (var 1)) (var 0)))) := by
      rw [subst, lift_num, subst, lift_num]
      rfl
    rw [← heq]
    exact Beta.root
  refine Steps.next h1 ?_
  have hinner : Steps (app (var 1) (app (app (num n) (var 1)) (var 0)))
      (iter (n + 1) (var 1) (var 0)) :=
    (church_apply n (var 1) (var 0)).context (app (var 1)) Beta.right
  exact (hinner.context lam Beta.body).context lam Beta.body

/-- Exact pure-β soundness of positivity test on zero: `isPosTerm (num 0) →* falseTerm`. -/
theorem church_is_pos_zero :
    Steps (app isPosTerm (num 0)) falseTerm := by
  have h1 : Beta (app isPosTerm (num 0))
      (app (app (num 0) (lam trueTerm)) falseTerm) := by
    have heq : subst 0 (num 0) (app (app (var 0) (lam trueTerm)) falseTerm) =
        app (app (num 0) (lam trueTerm)) falseTerm := by
      rw [subst, subst, subst, subst, subst_true, subst_false]
      rfl
    rw [← heq]
    exact Beta.root
  exact Steps.next h1 (church_apply 0 (lam trueTerm) falseTerm)

/-- Exact pure-β soundness of positivity test on positive numerals:
    `isPosTerm (num (n + 1)) →* trueTerm`. -/
theorem church_is_pos_succ (n : Nat) :
    Steps (app isPosTerm (num (n + 1))) trueTerm := by
  have h1 : Beta (app isPosTerm (num (n + 1)))
      (app (app (num (n + 1)) (lam trueTerm)) falseTerm) := by
    have heq : subst 0 (num (n + 1)) (app (app (var 0) (lam trueTerm)) falseTerm) =
        app (app (num (n + 1)) (lam trueTerm)) falseTerm := by
      rw [subst, subst, subst, subst, subst_true, subst_false]
      rfl
    rw [← heq]
    exact Beta.root
  refine Steps.next h1 ((church_apply (n + 1) (lam trueTerm) falseTerm).trans ?_)
  rw [iter]
  apply Steps.next Beta.root
  rw [subst_true]
  exact .refl

/-- Exact pure-β soundness of Church boolean conjunction `andTerm`. -/
theorem church_and_sound (p q : Bool) :
    Steps (app (app andTerm (if p then trueTerm else falseTerm))
               (if q then trueTerm else falseTerm))
          (if (p && q) then trueTerm else falseTerm) := by
  have hlift : ∀ (b : Bool) (d : Nat),
      lift d (if b then trueTerm else falseTerm) = (if b then trueTerm else falseTerm) := by
    intro b d
    cases b <;> simp [lift_true, lift_false]
  have hsubst : ∀ (b : Bool) (d : Nat) (w : Term),
      subst d w (if b then trueTerm else falseTerm) = (if b then trueTerm else falseTerm) := by
    intro b d w
    cases b <;> simp [subst_true, subst_false]
  let u := if p then trueTerm else falseTerm
  let v := if q then trueTerm else falseTerm
  have h1 : Beta (app (app andTerm u) v)
      (app (lam (app (app u (var 0)) falseTerm)) v) := by
    apply Beta.left
    have heq : subst 0 u (lam (app (app (var 1) (var 0)) falseTerm)) =
        lam (app (app u (var 0)) falseTerm) := by
      rw [subst, hlift p 0, subst, subst, subst_false]
      rfl
    rw [← heq]
    exact Beta.root
  have h2 : Beta (app (lam (app (app u (var 0)) falseTerm)) v)
      (app (app u v) falseTerm) := by
    have heq : subst 0 v (app (app u (var 0)) falseTerm) =
        app (app u v) falseTerm := by
      rw [subst, subst, hsubst p 0 v, subst_false]
      rfl
    rw [← heq]
    exact Beta.root
  refine Steps.next h1 (Steps.next h2 ?_)
  cases p with
  | true =>
    change Steps (app (app trueTerm v) falseTerm) v
    have h3 : Beta (app (app trueTerm v) falseTerm) (app (lam v) falseTerm) := by
      apply Beta.left
      have heq : subst 0 v (lam (var 1)) = lam v := by
        rw [subst, hlift q 0]
        rfl
      rw [← heq]
      exact Beta.root
    apply Steps.next h3
    apply Steps.next Beta.root
    rw [hsubst q 0 falseTerm]
    exact .refl
  | false =>
    change Steps (app (app falseTerm v) falseTerm) falseTerm
    have h3 : Beta (app (app falseTerm v) falseTerm) (app (lam (var 0)) falseTerm) := by
      apply Beta.left
      exact Beta.root
    apply Steps.next h3
    apply Steps.next Beta.root
    exact .refl

private def predStep : Term :=
  lam (lam (app (var 0) (app (var 1) (var 3))))

private theorem pred_iter_succ (k : Nat) :
    Steps (iter (k + 1) predStep (lam (var 1)))
          (lam (app (var 0) (iter k (var 2) (var 1)))) := by
  induction k with
  | zero =>
    change Steps (app predStep (lam (var 1))) (lam (app (var 0) (var 1)))
    have h1 : Beta (app predStep (lam (var 1)))
        (lam (app (var 0) (app (lam (var 2)) (var 2)))) := Beta.root
    apply Steps.next h1
    apply Steps.next (Beta.body (Beta.right Beta.root))
    exact .refl
  | succ m ih =>
    rw [iter]
    refine (ih.context (app predStep) Beta.right).trans ?_
    let g := lam (app (var 0) (iter m (var 2) (var 1)))
    have hlift_g : lift 0 g = lam (app (var 0) (iter m (var 3) (var 2))) := by
      change lam (app (lift 1 (var 0)) (lift 1 (iter m (var 2) (var 1)))) = _
      rw [lift_iter]
      rfl
    have h1 : Beta (app predStep g)
        (lam (app (var 0) (app (lam (app (var 0) (iter m (var 3) (var 2)))) (var 2)))) := by
      have heq : subst 0 g (lam (app (var 0) (app (var 1) (var 3)))) =
          lam (app (var 0) (app (lam (app (var 0) (iter m (var 3) (var 2)))) (var 2))) := by
        rw [subst, hlift_g]
        rfl
      rw [← heq]
      exact Beta.root
    apply Steps.next h1
    have h2 : Beta
        (lam (app (var 0) (app (lam (app (var 0) (iter m (var 3) (var 2)))) (var 2))))
        (lam (app (var 0) (iter (m + 1) (var 2) (var 1)))) := by
      apply Beta.body
      apply Beta.right
      have heq : subst 0 (var 2) (app (var 0) (iter m (var 3) (var 2))) =
          iter (m + 1) (var 2) (var 1) := by
        rw [subst, subst_iter]
        rfl
      rw [← heq]
      exact Beta.root
    exact Steps.single h2

/-- Exact pure-β soundness of Kleene's 11-node predecessor:
    `predTerm (num n) →* num (n - 1)`. -/
theorem church_pred_sound (n : Nat) :
    Steps (app predTerm (num n)) (num (n - 1)) := by
  have h1 : Beta (app predTerm (num n))
      (lam (lam (app (app (app (num n) predStep) (lam (var 1))) (lam (var 0))))) := by
    have heq : subst 0 (num n)
        (lam (lam (app (app (app (var 2) predStep) (lam (var 1))) (lam (var 0))))) =
        lam (lam (app (app (app (num n) predStep) (lam (var 1))) (lam (var 0)))) := by
      rw [subst, lift_num, subst, lift_num]
      rfl
    rw [← heq]
    exact Beta.root
  refine Steps.next h1 ?_
  have hbody : Steps
      (app (app (app (num n) predStep) (lam (var 1))) (lam (var 0)))
      (iter (n - 1) (var 1) (var 0)) := by
    refine ((church_apply n predStep (lam (var 1))).context
      (fun t => app t (lam (var 0))) Beta.left).trans ?_
    cases n with
    | zero =>
      change Steps (app (lam (var 1)) (lam (var 0))) (var 0)
      exact Steps.single Beta.root
    | succ k =>
      change Steps (app (iter (k + 1) predStep (lam (var 1))) (lam (var 0)))
        (iter k (var 1) (var 0))
      refine ((pred_iter_succ k).context (fun t => app t (lam (var 0))) Beta.left).trans ?_
      have h2 : Beta
          (app (lam (app (var 0) (iter k (var 2) (var 1)))) (lam (var 0)))
          (app (lam (var 0)) (iter k (var 1) (var 0))) := by
        have heq : subst 0 (lam (var 0)) (app (var 0) (iter k (var 2) (var 1))) =
            app (lam (var 0)) (iter k (var 1) (var 0)) := by
          rw [subst, subst_iter]
          rfl
        rw [← heq]
        exact Beta.root
      apply Steps.next h2
      exact Steps.single Beta.root
  exact (hbody.context lam Beta.body).context lam Beta.body

/-- Exact pure-β soundness of Church saturating subtraction:
    `subTerm (num a) (num b) →* num (a - b)`. -/
theorem church_sub_sound (a b : Nat) :
    Steps (app (app subTerm (num a)) (num b)) (num (a - b)) := by
  have h1 : Beta (app (app subTerm (num a)) (num b))
      (app (lam (app (app (var 0) predTerm) (num a))) (num b)) := by
    apply Beta.left
    have heq : subst 0 (num a) (lam (app (app (var 0) predTerm) (var 1))) =
        lam (app (app (var 0) predTerm) (num a)) := by
      simp only [subst, lift_num, subst_pred]
      rfl
    rw [← heq]
    exact Beta.root
  have h2 : Beta (app (lam (app (app (var 0) predTerm) (num a))) (num b))
      (app (app (num b) predTerm) (num a)) := by
    have heq : subst 0 (num b) (app (app (var 0) predTerm) (num a)) =
        app (app (num b) predTerm) (num a) := by
      simp only [subst, subst_pred, subst_num]
      rfl
    rw [← heq]
    exact Beta.root
  refine Steps.next h1 (Steps.next h2 ((church_apply b predTerm (num a)).trans ?_))
  clear h1 h2
  induction b with
  | zero => exact .refl
  | succ k ih =>
    rw [iter]
    refine (ih.context (app predTerm) Beta.right).trans ?_
    refine (church_pred_sound (a - k)).trans ?_
    rw [Nat.sub_sub]
    exact .refl

/-- Saturating-subtraction / `min` transfer identities for PID `(i|j|k)` simultaneous decrement. -/
theorem delta_min_identities (a b : Nat) :
    a - (a - b) = min a b ∧ a - min a b = a - b ∧ b - min a b = b - a := by
  omega

/-- Pure-β Church 3-tuple selector: `(tuple3 a b c) (λx. λy. λz. z) →* c`. -/
theorem church_tuple3_select (a b c : Term) :
    Steps (app (tuple3 a b c) (lam (lam (lam (var 0))))) c := by
  let sel := lam (lam (lam (var 0)))
  have h1 : Beta (app (tuple3 a b c) sel) (app (app (app sel a) b) c) := by
    have heq : subst 0 sel (app (app (app (var 0) (lift 0 a)) (lift 0 b)) (lift 0 c)) =
        app (app (app sel a) b) c := by
      rw [subst, subst, subst, subst_lift, subst_lift, subst_lift]
      rfl
    rw [← heq]
    exact Beta.root
  have h2 : Beta (app (app (app sel a) b) c) (app (app (lam (lam (var 0))) b) c) :=
    Beta.left (Beta.left Beta.root)
  have h3 : Beta (app (app (lam (lam (var 0))) b) c) (app (lam (var 0)) c) :=
    Beta.left Beta.root
  exact Steps.next h1 (Steps.next h2 (Steps.next h3 (Steps.single Beta.root)))

/-- Exact pure-β soundness of the canonical 3-register `$add` PID `(0||2); (1||2)`:
    `blindAddPid (num a) (num b) (num c) →* tuple3 (num 0) (num 0) (num (c + a + b))`. -/
theorem blind_add_pid_sound (a b c : Nat) :
    Steps (app (app (app blindAddPid (num a)) (num b)) (num c))
          (tuple3 (num 0) (num 0) (num (c + a + b))) := by
  have h1 : Beta (app (app (app blindAddPid (num a)) (num b)) (num c))
      (app (app (lam (lam (lam
        (app (app (app (var 0) (num 0)) (num 0))
          (lam (lam (app (app (var 3) (var 1))
            (app (app (num a) (var 1)) (app (app (var 4) (var 1)) (var 0))))))))))
        (num b)) (num c)) := by
    apply Beta.left
    apply Beta.left
    have heq : subst 0 (num a)
        (lam (lam (lam
          (app (app (app (var 0) (num 0)) (num 0))
            (lam (lam (app (app (var 3) (var 1))
              (app (app (var 5) (var 1)) (app (app (var 4) (var 1)) (var 0)))))))))) =
        lam (lam (lam
          (app (app (app (var 0) (num 0)) (num 0))
            (lam (lam (app (app (var 3) (var 1))
              (app (app (num a) (var 1)) (app (app (var 4) (var 1)) (var 0))))))))) := by
      simp only [subst, lift_num, subst_num]
      rfl
    rw [← heq]
    exact Beta.root
  have h2 : Beta
      (app (app (lam (lam (lam
        (app (app (app (var 0) (num 0)) (num 0))
          (lam (lam (app (app (var 3) (var 1))
            (app (app (num a) (var 1)) (app (app (var 4) (var 1)) (var 0))))))))))
        (num b)) (num c))
      (app (lam (lam
        (app (app (app (var 0) (num 0)) (num 0))
          (lam (lam (app (app (var 3) (var 1))
            (app (app (num a) (var 1)) (app (app (num b) (var 1)) (var 0)))))))))
        (num c)) := by
    apply Beta.left
    have heq : subst 0 (num b)
        (lam (lam
          (app (app (app (var 0) (num 0)) (num 0))
            (lam (lam (app (app (var 3) (var 1))
              (app (app (num a) (var 1)) (app (app (var 4) (var 1)) (var 0))))))))) =
        lam (lam
          (app (app (app (var 0) (num 0)) (num 0))
            (lam (lam (app (app (var 3) (var 1))
              (app (app (num a) (var 1)) (app (app (num b) (var 1)) (var 0)))))))) := by
      simp only [subst, lift_num, subst_num]
      rfl
    rw [← heq]
    exact Beta.root
  have h3 : Beta
      (app (lam (lam
        (app (app (app (var 0) (num 0)) (num 0))
          (lam (lam (app (app (var 3) (var 1))
            (app (app (num a) (var 1)) (app (app (num b) (var 1)) (var 0)))))))))
        (num c))
      (lam
        (app (app (app (var 0) (num 0)) (num 0))
          (lam (lam (app (app (num c) (var 1))
            (app (app (num a) (var 1)) (app (app (num b) (var 1)) (var 0)))))))) := by
    have heq : subst 0 (num c)
        (lam
          (app (app (app (var 0) (num 0)) (num 0))
            (lam (lam (app (app (var 3) (var 1))
              (app (app (num a) (var 1)) (app (app (num b) (var 1)) (var 0)))))))) =
        lam
          (app (app (app (var 0) (num 0)) (num 0))
            (lam (lam (app (app (num c) (var 1))
              (app (app (num a) (var 1)) (app (app (num b) (var 1)) (var 0))))))) := by
      simp only [subst, lift_num, subst_num]
      rfl
    rw [← heq]
    exact Beta.root
  refine Steps.next h1 (Steps.next h2 (Steps.next h3 ?_))
  have hinner : Steps
      (app (app (num c) (var 1)) (app (app (num a) (var 1)) (app (app (num b) (var 1)) (var 0))))
      (iter (c + a + b) (var 1) (var 0)) := by
    refine ((church_apply b (var 1) (var 0)).context
      (fun t => app (app (num c) (var 1)) (app (app (num a) (var 1)) t))
      (fun h => Beta.right (Beta.right h))).trans ?_
    refine ((church_apply a (var 1) (iter b (var 1) (var 0))).context
      (app (app (num c) (var 1))) Beta.right).trans ?_
    refine (church_apply c (var 1) (iter a (var 1) (iter b (var 1) (var 0)))).trans ?_
    rw [← iter_add, ← iter_add]
    have hsum : b + (a + c) = c + a + b := by omega
    rw [hsum]
    exact .refl
  have hnum : Steps
      (lam (lam (app (app (num c) (var 1))
        (app (app (num a) (var 1)) (app (app (num b) (var 1)) (var 0))))))
      (num (c + a + b)) :=
    (hinner.context lam Beta.body).context lam Beta.body
  have hres : Steps
      (lam (app (app (app (var 0) (num 0)) (num 0))
        (lam (lam (app (app (num c) (var 1))
          (app (app (num a) (var 1)) (app (app (num b) (var 1)) (var 0))))))))
      (lam (app (app (app (var 0) (num 0)) (num 0)) (num (c + a + b)))) :=
    (hnum.context (app (app (app (var 0) (num 0)) (num 0))) Beta.right).context lam Beta.body
  simpa only [tuple3, lift_num] using hres

/-- Exact pure-β soundness of unguarded bounded calls: `(num t) step s →* iter t step s`. -/
theorem blind_call_unguarded_sound (t : Nat) (step s : Term) :
    Steps (app (app (num t) step) s) (iter t step s) :=
  church_apply t step s

/-! ## v0.6.0 Guarded Bounded Call (`for (t) while (guard > 0)`) Soundness & Counter Invariant -/

/-- Pure-β guarded step wrapper `λs. (guard s) (λ_. step s) s` (zero η-conversion). -/
def guardedStep (guard step : Term) : Term :=
  lam (app (app (app (lift 0 guard) (var 0))
    (lam (app (lift 0 (lift 0 step)) (var 1)))) (var 0))

/-- Abstract bounded guarded iteration `for (t) while (g x > 0) { x := f x }`. -/
def guardedIter {σ : Type} : Nat → (σ → Nat) → (σ → σ) → σ → σ
  | 0, _, _, x => x
  | t + 1, g, f, x =>
      if g x = 0 then x
      else guardedIter t g f (f x)

private theorem subst1_lift0_lift0 (u t : Term) :
    subst 1 u (lift 0 (lift 0 t)) = lift 0 t := by
  rw [← lift_lift 0 0 (Nat.le_refl 0) t, subst_lift]

private theorem guardedStep_beta_root (guard step s : Term) :
    Beta (app (guardedStep guard step) s)
         (app (app (app guard s) (lam (app (lift 0 step) (lift 0 s)))) s) := by
  have heq : subst 0 s
      (app (app (app (lift 0 guard) (var 0))
        (lam (app (lift 0 (lift 0 step)) (var 1)))) (var 0)) =
      app (app (app guard s) (lam (app (lift 0 step) (lift 0 s)))) s := by
    simp only [subst, Nat.zero_add, subst_lift, subst1_lift0_lift0]
    rfl
  rw [← heq]
  exact Beta.root

/-- **Theorem 1a (`guardedStep_sound_zero`)**: When `guard s →* num 0`, a guarded step freezes
    state `s` in pure-β (`guardedStep guard step s →* s`). -/
theorem guardedStep_sound_zero (guard step s : Term)
    (hguard : Steps (app guard s) (num 0)) :
    Steps (app (guardedStep guard step) s) s := by
  apply Steps.next (guardedStep_beta_root guard step s)
  refine (hguard.context
    (fun t => app (app t (lam (app (lift 0 step) (lift 0 s)))) s)
    (fun h => Beta.left (Beta.left h))).trans ?_
  exact church_apply 0 (lam (app (lift 0 step) (lift 0 s))) s

/-- **Theorem 1b (`guardedStep_sound_pos`)**: When `guard s →* num (k + 1)`, a guarded step
    advances state `s` to `step s` in pure-β (`guardedStep guard step s →* step s`). -/
theorem guardedStep_sound_pos (guard step s : Term) (k : Nat)
    (hguard : Steps (app guard s) (num (k + 1))) :
    Steps (app (guardedStep guard step) s) (app step s) := by
  apply Steps.next (guardedStep_beta_root guard step s)
  refine (hguard.context
    (fun t => app (app t (lam (app (lift 0 step) (lift 0 s)))) s)
    (fun h => Beta.left (Beta.left h))).trans ?_
  refine (church_apply (k + 1) (lam (app (lift 0 step) (lift 0 s))) s).trans ?_
  rw [iter]
  apply Steps.next Beta.root
  rw [subst, subst_lift, subst_lift]
  exact .refl

private theorem guardedIter_succ_right {σ : Type} (g : σ → Nat) (f : σ → σ) :
    ∀ (t : Nat) (x : σ),
      guardedIter (t + 1) g f x =
        if g (guardedIter t g f x) = 0 then guardedIter t g f x
        else f (guardedIter t g f x)
  | 0, x => by
      simp only [guardedIter]
      split <;> simp_all
  | t + 1, x => by
      by_cases h0 : g x = 0
      · simp only [guardedIter, h0, ↓reduceIte]
      · simp only [guardedIter, h0, ↓reduceIte]
        exact guardedIter_succ_right g f t (f x)

/-- **Theorem 2 (`blind_call_guarded_sound`)**: Full inductive pure-β soundness of Rule B3
    bounded guarded calls (`(num t) (guardedStep guard step) (enc x) →* enc (guardedIter t g f x)`). -/
theorem blind_call_guarded_sound {σ : Type} (guard step : Term) (enc : σ → Term)
    (g : σ → Nat) (f : σ → σ)
    (hguard : ∀ x, Steps (app guard (enc x)) (num (g x)))
    (hstep : ∀ x, g x ≠ 0 → Steps (app step (enc x)) (enc (f x)))
    (t : Nat) (x : σ) :
    Steps (app (app (num t) (guardedStep guard step)) (enc x)) (enc (guardedIter t g f x)) := by
  refine (church_apply t (guardedStep guard step) (enc x)).trans ?_
  induction t with
  | zero => exact .refl
  | succ k ih =>
    rw [iter, guardedIter_succ_right]
    refine (ih.context (app (guardedStep guard step)) Beta.right).trans ?_
    let cur := guardedIter k g f x
    cases hg : g cur with
    | zero =>
      simp only [↓reduceIte]
      exact guardedStep_sound_zero guard step (enc cur) (hg ▸ hguard cur)
    | succ m =>
      have hne : g cur ≠ 0 := by omega
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      refine (guardedStep_sound_pos guard step (enc cur) m (hg ▸ hguard cur)).trans ?_
      exact hstep cur hne

/-- **Theorem 3 (`blind_call_guarded_counter_invariant`)**: Exact closed-form invariant for the
    canonical guarded counter (`PID 16669` / `$counter`): closed guard `g = 0` freezes at `acc`,
    open guard `g > 0` advances by exact logical step count `acc + t`. -/
theorem blind_call_guarded_counter_invariant (g acc : Nat) :
    ∀ t : Nat,
      guardedIter t Prod.fst (fun p => (p.1, p.2 + 1)) (g, acc) =
        (g, if g = 0 then acc else acc + t)
  | 0 => by simp [guardedIter]
  | t + 1 => by
      simp only [guardedIter]
      by_cases hg : g = 0
      · simp [hg]
      · simp only [hg, ↓reduceIte]
        rw [blind_call_guarded_counter_invariant g (acc + 1) t]
        simp only [hg, ↓reduceIte]
        congr 1
        omega

end Pimp.PidCompile
