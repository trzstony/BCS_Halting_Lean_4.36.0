module

public import Papers.LowTotalDegree.BCSHalting.ComparisonRowParityMoments

/-! Convert the average over positions into the unpositioned second moment,
and apply the fourth-moment certificate on the same law. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.ComparisonOperatorCauchy

open Matrix QuantumParallelRepetition
open scoped BigOperators ComplexOrder MatrixOrder

variable {N Ω : Type} [Fintype N] [DecidableEq N] [Fintype Ω]

/-- Match the independent uniform choice of a position. -/
noncomputable def positionWeight (p : Ω → ℝ) (a : Fin 3 × Ω) : ℝ :=
  p a.2 / 3

theorem sum_positionWeight (p : Ω → ℝ) (f : Fin 3 × Ω → ℝ) :
    ∑ a, positionWeight p a * f a =
      (1 / 3 : ℝ) * ∑ x, p x * (f (0, x) + f (1, x) + f (2, x)) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Fin.sum_univ_three]
  unfold positionWeight
  ring

theorem positionWeight_normalized (p : Ω → ℝ) (hp : ∑ x, p x = 1) :
    ∑ a : Fin 3 × Ω, positionWeight p a = 1 := by
  rw [show (∑ a : Fin 3 × Ω, positionWeight p a) =
    ∑ a : Fin 3 × Ω, positionWeight p a * (1 : ℝ) by simp, sum_positionWeight]
  norm_num [← Finset.sum_mul, hp]

/-- Marginalize the independent uniform position without changing the row law. -/
noncomputable def unpositionedWeight {F X Y : Type} [Fintype F] {b k : ℕ}
    (p : X → Y → ℝ) (a : ComparisonRowSampling.Row X Y F b k) : ℝ :=
  3 * ComparisonRowSampling.weight p (0, a)

theorem positionWeight_unpositioned {F X Y : Type} [Fintype F] {b k : ℕ}
    (p : X → Y → ℝ) (a : PositionedRow X Y F b k) :
    positionWeight (unpositionedWeight p) a = ComparisonRowSampling.weight p a := by
  unfold positionWeight unpositionedWeight ComparisonRowSampling.weight
  ring

theorem unpositionedWeight_normalized {F X Y : Type} [Field F] [Fintype F]
    [Fintype X] [Fintype Y] {b k : ℕ}
    (p : X → Y → ℝ) (hp : ∑ x, ∑ y, p x y = 1) :
    ∑ a : ComparisonRowSampling.Row X Y F b k, unpositionedWeight p a = 1 := by
  have h := ComparisonRowSampling.weight_normalized (F := F) (b := b) (k := k) p hp
  simp_rw [← positionWeight_unpositioned] at h
  rw [show (∑ a : PositionedRow X Y F b k, positionWeight (unpositionedWeight p) a) =
      ∑ a : PositionedRow X Y F b k, positionWeight (unpositionedWeight p) a * (1 : ℝ) by simp,
    sum_positionWeight] at h
  norm_num [← Finset.sum_mul] at h
  linarith

/-- The three complementary half-pairs; Bob's two factors retain their order. -/
noncomputable def positionedHalfPair (V₀ V₁ V₂ : Ω → Matrix N N ℂ)
    (a : Fin 3 × Ω) : Matrix N N ℂ :=
  byPosition (halfPair (V₁ a.2) (V₂ a.2)) (halfPair (V₀ a.2) (V₂ a.2))
    (halfPair (V₀ a.2) (V₁ a.2)) a.1

omit [DecidableEq N] in
/-- Uniform positions give the same mean for the selected operator and
the half-sum of the other two operators. -/
theorem mean_positionedHalfPair (ρ : DensityMatrix N) (p : Ω → ℝ)
    (V₀ V₁ V₂ : Ω → Matrix N N ℂ) :
    (∑ a, positionWeight p a * expect ρ (positionedHalfPair V₀ V₁ V₂ a)) =
      ∑ a, positionWeight p a * expect ρ (byPosition (V₀ a.2) (V₁ a.2) (V₂ a.2) a.1) := by
  rw [sum_positionWeight, sum_positionWeight]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  norm_num [positionedHalfPair, byPosition, halfPair, expect_real_smul, expect_add]
  left
  ring

/-- The second and fourth moment hypotheses of the conditional projection
lemma, stated entirely in terms of the actual joint-reflection moments. -/
theorem position_moment_bounds (ρ : DensityMatrix N) (p : Ω → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp₁ : ∑ x, p x = 1)
    (V₀ V₁ V₂ : Ω → Matrix N N ℂ)
    (hh₀ : ∀ x, (V₀ x).IsHermitian) (hh₁ : ∀ x, (V₁ x).IsHermitian)
    (hh₂ : ∀ x, (V₂ x).IsHermitian)
    (h₀ : ∀ x, V₀ x * V₀ x = 1) (h₁ : ∀ x, V₁ x * V₁ x = 1)
    (h₂ : ∀ x, V₂ x * V₂ x = 1) :
    let R := positionedHalfPair V₀ V₁ V₂
    let u := ∑ a, positionWeight p a * expect ρ (byPosition (V₀ a.2) (V₁ a.2) (V₂ a.2) a.1)
    let d := ∑ a, positionWeight p a * expect ρ (quadratic (R a))
    let w := ∑ a, positionWeight p a * expect ρ (quadratic (R a) ^ 2)
    3 * u ^ 2 - 1 ≤ 2 * d ∧ 64 * w ≤ 277 - 363 * u + 150 * d := by
  dsimp only
  constructor
  · apply three_reflection_second_moment ρ p hp hp₁ V₀ V₁ V₂ hh₀ hh₁ hh₂ h₀ h₁ h₂
    · rw [sum_positionWeight]
      simp only [expect_add]
      norm_num [byPosition]
      ring
    · rw [sum_positionWeight]
      norm_num [positionedHalfPair, byPosition, quadratic_halfPair _ _ (h₀ _) (h₁ _),
        quadratic_halfPair _ _ (h₀ _) (h₂ _), quadratic_halfPair _ _ (h₁ _) (h₂ _),
        expect_add, add_comm, add_left_comm]
      ring_nf
  · have hr (a : Fin 3 × Ω) :
        (positionedHalfPair V₀ V₁ V₂ a).IsHermitian ∧
          -1 ≤ positionedHalfPair V₀ V₁ V₂ a ∧ positionedHalfPair V₀ V₁ V₂ a ≤ 1 := by
      unfold positionedHalfPair byPosition
      split_ifs
      · exact halfPair_bounds _ _ (hh₁ _) (hh₂ _) (h₁ _) (h₂ _)
      · exact halfPair_bounds _ _ (hh₀ _) (hh₂ _) (h₀ _) (h₂ _)
      · exact halfPair_bounds _ _ (hh₀ _) (hh₁ _) (h₀ _) (h₁ _)
    have hfour := weighted_fourth_moment ρ (positionWeight p)
      (fun a => div_nonneg (hp a.2) (by norm_num)) (positionWeight_normalized p hp₁)
      (positionedHalfPair V₀ V₁ V₂) (fun a => (hr a).1) (fun a => (hr a).2.1)
      (fun a => (hr a).2.2)
    rw [mean_positionedHalfPair] at hfour
    exact hfour

omit [Fintype Ω] [DecidableEq N] in
theorem expect_mono (ρ : DensityMatrix N) {A B : Matrix N N ℂ} (h : A ≤ B) :
    expect ρ A ≤ expect ρ B := by
  classical
  have h' := trace_mul_posSemidef_nonneg ρ.positive (Matrix.le_iff.mp h)
  simpa only [expect, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, sub_nonneg] using h'

/-- The fourth moment of the joint reflected half-pairs is at most one. -/
theorem position_fourth_le_one (ρ : DensityMatrix N) (p : Ω → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp₁ : ∑ x, p x = 1)
    (V₀ V₁ V₂ : Ω → Matrix N N ℂ)
    (hh₀ : ∀ x, (V₀ x).IsHermitian) (hh₁ : ∀ x, (V₁ x).IsHermitian)
    (hh₂ : ∀ x, (V₂ x).IsHermitian)
    (h₀ : ∀ x, V₀ x * V₀ x = 1) (h₁ : ∀ x, V₁ x * V₁ x = 1)
    (h₂ : ∀ x, V₂ x * V₂ x = 1) :
    (∑ a, positionWeight p a * expect ρ (quadratic (positionedHalfPair V₀ V₁ V₂ a) ^ 2)) ≤ 1 := by
  have h (a : Fin 3 × Ω) : quadratic (positionedHalfPair V₀ V₁ V₂ a) ^ 2 ≤ 1 := by
    unfold positionedHalfPair byPosition
    split_ifs
    · rw [quadratic_halfPair _ _ (h₁ _) (h₂ _)]
      exact (symProduct_square_bounds _ _ (hh₁ _) (hh₂ _) (h₁ _) (h₂ _)).2
    · rw [quadratic_halfPair _ _ (h₀ _) (h₂ _)]
      exact (symProduct_square_bounds _ _ (hh₀ _) (hh₂ _) (h₀ _) (h₂ _)).2
    · rw [quadratic_halfPair _ _ (h₀ _) (h₁ _)]
      exact (symProduct_square_bounds _ _ (hh₀ _) (hh₁ _) (h₀ _) (h₁ _)).2
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (expect_mono ρ (h a))
      (div_nonneg (hp a.2) (by norm_num) : 0 ≤ positionWeight p a)
  change (∑ a, positionWeight p a * expect ρ (quadratic (positionedHalfPair V₀ V₁ V₂ a) ^ 2)) ≤
    ∑ a, positionWeight p a * expect ρ 1 at hsum
  simpa only [expect_one, mul_one, positionWeight_normalized p hp₁] using hsum

end Papers.LowTotalDegree.BCSHalting.ComparisonOperatorCauchy
