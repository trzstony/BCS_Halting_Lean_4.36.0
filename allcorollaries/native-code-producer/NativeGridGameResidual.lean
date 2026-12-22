import NativeGridMatrixResidual

/-! Exact polynomial equations for fixed finite-dimensional strategies.
All square roots of state/measurement effects are represented by bounded
Gram-factor coordinates, and feasibility includes the original score. -/
set_option autoImplicit false
namespace HaltingLCS.NativeGridFeasibility

open scoped BigOperators ComplexOrder MatrixOrder Kronecker


namespace GridGame

variable {d : ℕ}

def sumExpr {α : Type*} (s : List α) (f : α → Expr d) : Expr d :=
  s.foldr (fun a r => Expr.add (f a) r) (.const 0)

theorem real_sumExpr {α : Type*} (s : List α) (f : α → Expr d) (x : Fin d → ℝ) :
    (sumExpr s f).real x = (s.map fun a => (f a).real x).sum := by
  induction s with
  | nil => simp [sumExpr, Expr.real]
  | cons a s ih =>
    change (f a).real x + (sumExpr s f).real x = _
    simp [ih]

theorem sumExpr_nonneg {α : Type*} (s : List α) (f : α → Expr d)
    (x : Fin d → ℝ) (h : ∀ a ∈ s, 0 ≤ (f a).real x) :
    0 ≤ (sumExpr s f).real x := by
  induction s with
  | nil => simp [sumExpr, Expr.real]
  | cons a s ih =>
    change 0 ≤ (f a).real x + (sumExpr s f).real x
    exact add_nonneg (h a (by simp)) (ih (fun a ha => h a (by simp [ha])))

theorem sumExpr_zero_iff {α : Type*} (s : List α) (f : α → Expr d)
    (x : Fin d → ℝ) (h : ∀ a ∈ s, 0 ≤ (f a).real x) :
    (sumExpr s f).real x = 0 ↔ ∀ a ∈ s, (f a).real x = 0 := by
  induction s with
  | nil => simp [sumExpr, Expr.real]
  | cons a s ih =>
    change (f a).real x + (sumExpr s f).real x = 0 ↔ _
    have htail : ∀ a ∈ s, 0 ≤ (f a).real x := fun a ha => h a (by simp [ha])
    rw [add_eq_zero_iff_of_nonneg (h a (by simp)) (sumExpr_nonneg _ _ _ htail), ih htail]
    simp

theorem sumExpr_real_fintype {α : Type*} [Fintype α] [DecidableEq α]
    (s : List α) (hs : s.Nodup) (hall : ∀ a, a ∈ s) (f : α → Expr d)
    (x : Fin d → ℝ) : (sumExpr s f).real x = ∑ a, (f a).real x := by
  rw [real_sumExpr]
  have he : s.toFinset = Finset.univ := by ext i; simp [hall]
  rw [← he, List.sum_toFinset _ hs]

/-- Finite lists are explicit inputs: nodup and coverage are mathematical
certificates, not part of the verifier's arithmetic calculation. -/
structure Enumeration (α : Type*) where
  list : List α
  nodup : list.Nodup
  all_mem : ∀ a : α, a ∈ list

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

def normalizationError (ei : Enumeration ι) (E : MatrixExpr.Mat d ι ι) : Expr d :=
  CExpr.error (CExpr.sub (MatrixExpr.trace ei.list E) CExpr.one)

def measurementError (ei : Enumeration ι) (ea : Enumeration α)
    (E : α → MatrixExpr.Mat d ι ι) : Expr d :=
  sumExpr ei.list fun i => sumExpr ei.list fun j =>
    CExpr.error (CExpr.sub (CExpr.sum ea.list fun a => E a i j)
      (if i = j then CExpr.one else CExpr.zero))

omit [Fintype ι] [DecidableEq ι] in
theorem normalizationError_nonneg (ei : Enumeration ι)
    (E : MatrixExpr.Mat d ι ι) (x : Fin d → ℝ) :
    0 ≤ (normalizationError ei E).real x := CExpr.error_nonneg _ _

theorem normalizationError_zero_iff (ei : Enumeration ι)
    (E : MatrixExpr.Mat d ι ι) (x : Fin d → ℝ) :
    (normalizationError ei E).real x = 0 ↔ Matrix.trace (MatrixExpr.eval E x) = 1 := by
  rw [normalizationError, CExpr.error_eq_zero_iff, CExpr.eval_sub,
    MatrixExpr.eval_trace ei.list ei.nodup ei.all_mem, CExpr.eval_one, sub_eq_zero]

omit [Fintype ι] [Fintype α] [DecidableEq α] in
theorem measurementError_nonneg (ei : Enumeration ι) (ea : Enumeration α)
    (E : α → MatrixExpr.Mat d ι ι) (x : Fin d → ℝ) :
    0 ≤ (measurementError ei ea E).real x := by
  apply sumExpr_nonneg; intro i _
  apply sumExpr_nonneg; intro j _
  exact CExpr.error_nonneg _ _

omit [Fintype ι] in
theorem measurementError_zero_iff (ei : Enumeration ι) (ea : Enumeration α)
    (E : α → MatrixExpr.Mat d ι ι) (x : Fin d → ℝ) :
    (measurementError ei ea E).real x = 0 ↔ ∑ a : α, MatrixExpr.eval (E a) x = 1 := by
  rw [measurementError, sumExpr_zero_iff _ _ _]
  · simp only [ei.all_mem, true_implies]
    constructor
    · intro h
      ext i j
      have hh : ∀ t ∈ ei.list,
          0 ≤ (CExpr.error (CExpr.sub (CExpr.sum ea.list fun a => E a i t)
            (if i = t then CExpr.one else CExpr.zero))).real x :=
        fun _ _ => CExpr.error_nonneg _ _
      have hj := (sumExpr_zero_iff ei.list _ x hh).mp (h i) j (ei.all_mem j)
      rw [CExpr.error_eq_zero_iff, CExpr.eval_sub, sub_eq_zero, CExpr.eval_sum,
        MatrixExpr.sum_list_eq_fintype ea.list ea.nodup ea.all_mem] at hj
      by_cases hij : i = j <;> simpa [MatrixExpr.eval, Matrix.sum_apply, Matrix.one_apply, hij] using hj
    · intro h i
      apply (sumExpr_zero_iff _ _ _ (fun _ _ => CExpr.error_nonneg _ _)).mpr
      intro j _
      have hj := congrArg (fun M : Matrix ι ι ℂ => M i j) h
      rw [CExpr.error_eq_zero_iff, CExpr.eval_sub, sub_eq_zero, CExpr.eval_sum,
        MatrixExpr.sum_list_eq_fintype ea.list ea.nodup ea.all_mem]
      by_cases hij : i = j <;> simpa [MatrixExpr.eval, Matrix.sum_apply, Matrix.one_apply, hij] using hj
  · intro i _
    apply sumExpr_nonneg; intro j _
    exact CExpr.error_nonneg _ _

namespace FixedGame


variable {X Y A B P Q : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype P] [Fintype Q] [DecidableEq X] [DecidableEq Y] [DecidableEq A]
  [DecidableEq B] [DecidableEq P] [DecidableEq Q]

structure Enums (X Y A B P Q : Type) where
  questionsA : Enumeration X
  questionsB : Enumeration Y
  answersA : Enumeration A
  answersB : Enumeration B
  alice : Enumeration P
  bob : Enumeration Q
  joint : Enumeration (P × Q)

structure Factors (d : ℕ) (X Y A B P Q : Type) where
  state : MatrixExpr.Mat d (P × Q) (P × Q)
  alice : X → A → MatrixExpr.Mat d P P
  bob : Y → B → MatrixExpr.Mat d Q Q

def stateEffect (E : Enums X Y A B P Q) (F : Factors d X Y A B P Q) :=
  MatrixExpr.gram E.joint.list F.state

def aliceEffect (E : Enums X Y A B P Q) (F : Factors d X Y A B P Q) (x : X) (a : A) :=
  MatrixExpr.gram E.alice.list (F.alice x a)

def bobEffect (E : Enums X Y A B P Q) (F : Factors d X Y A B P Q) (y : Y) (b : B) :=
  MatrixExpr.gram E.bob.list (F.bob y b)

def outcome (E : Enums X Y A B P Q) (F : Factors d X Y A B P Q)
    (x : X) (y : Y) (a : A) (b : B) : Expr d :=
  (MatrixExpr.trace E.joint.list
    (MatrixExpr.multiply E.joint.list (stateEffect E F)
      (MatrixExpr.kron (aliceEffect E F x a) (bobEffect E F y b)))).1

def score (E : Enums X Y A B P Q) (F : Factors d X Y A B P Q)
    (w : X → Y → ℚ) (payoff : X → Y → A → B → Bool) : Expr d :=
  sumExpr E.questionsA.list fun x =>
    sumExpr E.questionsB.list fun y =>
      .mul (.const (w x y)) (sumExpr E.answersA.list fun a =>
        sumExpr E.answersB.list fun b =>
          if payoff x y a b then outcome E F x y a b else .const 0)

def residual (E : Enums X Y A B P Q) (F : Factors d X Y A B P Q)
    (w : X → Y → ℚ) (payoff : X → Y → A → B → Bool) (a : ℚ) : Expr d :=
  .add (normalizationError E.joint (stateEffect E F))
    (.add (sumExpr E.questionsA.list fun x =>
      measurementError E.alice E.answersA (aliceEffect E F x))
      (.add (sumExpr E.questionsB.list fun y =>
        measurementError E.bob E.answersB (bobEffect E F y))
        (.max (.const 0) (.add (.const a) (.neg (score E F w payoff))))))

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype P] [Fintype Q] [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] in
theorem residual_nonneg (E : Enums X Y A B P Q) (F : Factors d X Y A B P Q)
    (w : X → Y → ℚ) (payoff : X → Y → A → B → Bool) (a : ℚ)
    (z : Fin d → ℝ) :
    0 ≤ (residual E F w payoff a).real z := by
  change 0 ≤ _ + (_ + (_ + max 0 _))
  exact add_nonneg (normalizationError_nonneg _ _ _) (add_nonneg
    (sumExpr_nonneg _ _ _ (fun _ _ => measurementError_nonneg _ _ _ _))
    (add_nonneg (sumExpr_nonneg _ _ _ (fun _ _ => measurementError_nonneg _ _ _ _))
       (le_max_left _ _)))

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem residual_zero_iff (E : Enums X Y A B P Q) (F : Factors d X Y A B P Q)
    (w : X → Y → ℚ) (payoff : X → Y → A → B → Bool) (a : ℚ)
    (z : Fin d → ℝ) :
    (residual E F w payoff a).real z = 0 ↔
      Matrix.trace (MatrixExpr.eval (stateEffect E F) z) = 1 ∧
      (∀ x : X, ∑ b : A, MatrixExpr.eval (aliceEffect E F x b) z = 1) ∧
      (∀ y : Y, ∑ b : B, MatrixExpr.eval (bobEffect E F y b) z = 1) ∧
      (a : ℝ) ≤ (score E F w payoff).real z := by
  change _ + (_ + (_ + max 0 ((a : ℝ) + -(score E F w payoff).real z))) = 0 ↔ _
  have hA : 0 ≤ (sumExpr E.questionsA.list fun x =>
      measurementError E.alice E.answersA (aliceEffect E F x)).real z :=
    sumExpr_nonneg _ _ _ (fun _ _ => measurementError_nonneg _ _ _ _)
  have hB : 0 ≤ (sumExpr E.questionsB.list fun y =>
      measurementError E.bob E.answersB (bobEffect E F y)).real z :=
    sumExpr_nonneg _ _ _ (fun _ _ => measurementError_nonneg _ _ _ _)
  rw [add_eq_zero_iff_of_nonneg (normalizationError_nonneg _ _ _) (add_nonneg hA
    (add_nonneg hB (le_max_left _ _))),
    add_eq_zero_iff_of_nonneg hA (add_nonneg hB (le_max_left _ _)),
    add_eq_zero_iff_of_nonneg hB (le_max_left _ _),
    normalizationError_zero_iff,
    sumExpr_zero_iff _ _ _ (fun _ _ => measurementError_nonneg _ _ _ _),
    sumExpr_zero_iff _ _ _ (fun _ _ => measurementError_nonneg _ _ _ _)]
  simp only [E.questionsA.all_mem, E.questionsB.all_mem, true_implies,
    measurementError_zero_iff, max_eq_left_iff, ← sub_eq_add_neg, sub_nonpos]

end FixedGame

end GridGame
end HaltingLCS.NativeGridFeasibility
#print axioms HaltingLCS.NativeGridFeasibility.GridGame.FixedGame.residual_zero_iff
