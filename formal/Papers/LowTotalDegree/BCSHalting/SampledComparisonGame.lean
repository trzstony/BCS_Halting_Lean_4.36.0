module

public import Papers.LowTotalDegree.BCSHalting.ThreeVariableLegalize

/-! The verifier samples a hidden index, then sends only its two questions.
The right-hand side and checked answer slot are read from the received questions. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.SampledComparisonGame

open QuantumParallelRepetition ProjectiveLegalRows ComparisonOperatorCauchy
open scoped BigOperators Kronecker

abbrev Answer := Bool × Bool × Bool

variable {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]

open Classical in
noncomputable def pushedWeight (p : I → ℝ) (qx : I → X) (qy : I → Y)
    (x : X) (y : Y) : ℝ :=
  ∑ i, if qx i = x ∧ qy i = y then p i else 0

open Classical in
theorem sum_pushedWeight (p : I → ℝ) (qx : I → X) (qy : I → Y) (f : X → Y → ℝ) :
    ∑ x, ∑ y, pushedWeight p qx qy x y * f x y =
      ∑ i, p i * f (qx i) (qy i) := by
  unfold pushedWeight
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset Y))
    (t := (Finset.univ : Finset I))]
  rw [Finset.sum_comm (s := (Finset.univ : Finset X)) (t := (Finset.univ : Finset I))]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [ite_and]
  simp [Finset.sum_ite_irrel, eq_comm]

open Classical in
/-- An indexed sampler may send the same question pair on multiple outcomes. -/
noncomputable def game (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1)
    (qx : I → X) (qy : I → Y) (rhs : X → Bool) (slot : X → Y → Fin 3) :
    Game X Y Answer Bool where
  questionWeight := pushedWeight p qx qy
  weight_nonneg x y := by
    classical
    exact Finset.sum_nonneg (fun i _ => by split <;> first | exact hp i | exact le_rfl)
  weight_normalized := by simpa [hp₁] using sum_pushedWeight p qx qy (fun _ _ => 1)
  predicate x y a b := decide (parity3 a = rhs x ∧ responseAtSlot a (slot x y) = b)

variable (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1)
  (qx : I → X) (qy : I → Y) (rhs : X → Bool) (slot : X → Y → Fin 3)

theorem exists_legal_projective (S : Strategy (game p hp hp₁ qx qy rhs slot)) :
    ∃ T : Strategy (game p hp hp₁ qx qy rhs slot), GameDilation.IsProjective T ∧
      (∀ x a, parity3 a ≠ rhs x → (T.aliceMeasurement x).effect a = 0) ∧
      S.winProbability ≤ T.winProbability := by
  apply exists_legal_projective_win_ge S (false, false, false) false
    (fun x a => parity3 a = rhs x) (fun x => repairThreeAnswer (rhs x))
    (fun x => repairThreeAnswer_legal (rhs x))
  intro x y a b _ ha
  have h : parity3 a = rhs x := (decide_eq_true_eq.mp ha).1
  rwa [repairThreeAnswer_eq_of_legal h]


noncomputable def correlation (S : Strategy (game p hp hp₁ qx qy rhs slot))
    (x : X) (y : Y) : ℝ :=
  expect S.state
    (observe (S.aliceMeasurement x) (fun a => (signBit (responseAtSlot a (slot x y)) : ℂ)) ⊗ₖ
      observe (S.bobMeasurement y) (fun b => (signBit b : ℂ)))

/-- The signed correlation is twice the actual score minus one, provided
illegal outcomes have zero effect. Hidden samples are used only in the average. -/
theorem sum_correlation_eq (S : Strategy (game p hp hp₁ qx qy rhs slot))
    (hlegal : ∀ x a, parity3 a ≠ rhs x → (S.aliceMeasurement x).effect a = 0) :
    (∑ i, p i * correlation p hp hp₁ qx qy rhs slot S (qx i) (qy i)) =
      2 * S.winProbability - 1 := by
  let win (x : X) (y : Y) := ∑ a, ∑ b,
    if (game p hp hp₁ qx qy rhs slot).predicate x y a b = true
    then S.outcomeProbability x y a b else 0
  let miss (x : X) (y : Y) := ∑ a, ∑ b,
    if responseAtSlot a (slot x y) = b then 0 else S.outcomeProbability x y a b
  have hs (x y) : win x y + miss x y = 1 := by
    unfold win miss
    simp only [← Finset.sum_add_distrib]
    rw [← S.outcomeProbability_normalized x y]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    by_cases h : parity3 a = rhs x
    · by_cases hm : responseAtSlot a (slot x y) = b <;> simp [game, h, hm]
    · have hz := hlegal x a h
      simp [Strategy.outcomeProbability, Strategy.jointEffect, hz]
  have he (x y) : correlation p hp hp₁ qx qy rhs slot S x y = 2 * win x y - 1 := by
    unfold correlation
    rw [expect_sign_eq_one_sub_twice_mismatch]
    change 1 - 2 * miss x y = _
    linarith only [hs x y]
  have hwin : S.winProbability = ∑ i, p i * win (qx i) (qy i) :=
    sum_pushedWeight p qx qy win
  simp_rw [he, mul_sub, mul_one, Finset.sum_sub_distrib, hp₁, hwin]
  rw [Finset.mul_sum]
  apply congrArg (fun z : ℝ => z - 1)
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

end Papers.LowTotalDegree.BCSHalting.SampledComparisonGame
