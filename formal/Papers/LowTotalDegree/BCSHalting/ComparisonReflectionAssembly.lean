module

public import Papers.LowTotalDegree.BCSHalting.ComparisonPositionMoments
public import Papers.LowTotalDegree.BCSHalting.ComparisonConditionalGeometry

/-! Assemble the conditional and positional estimates for three paired reflections. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.ComparisonOperatorCauchy

open Matrix QuantumParallelRepetition FiniteConditionalProjection
open scoped BigOperators Kronecker ComplexOrder MatrixOrder InnerProductSpace

variable {Ω K n m : Type} [Fintype Ω] [DecidableEq K]
  [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

theorem comparison_of_paired_reflections
    (ρ : DensityMatrix (n × m)) (p : Ω → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp₁ : ∑ x, p x = 1)
    (key : Fin 3 × Ω → K)
    (Y : Fin 3 × Ω → Matrix n n ℂ) (B : K → Matrix m m ℂ)
    (Q : Fin 3 × Ω → Matrix m m ℂ)
    (hY : ∀ a, (Y a).IsHermitian) (hB : ∀ j, (B j).IsHermitian)
    (hQ : ∀ a, (Q a).IsHermitian)
    (hy : ∀ a, Y a * Y a = 1) (hb : ∀ j, B j * B j = 1)
    (τ : ℝ)
    (hτ : (∑ a, positionWeight p a *
      ⟪mean (positionWeight p) key
        (fun x => stateVector ρ (Y x ⊗ₖ (1 : Matrix m m ℂ))) (key a),
        stateVector ρ ((1 : Matrix n n ℂ) ⊗ₖ Q a)⟫_ℝ) ≤ τ) :
    let V (i : Fin 3) (x : Ω) := Y (i, x) ⊗ₖ B (key (i, x))
    let R := positionedHalfPair (V 0) (V 1) (V 2)
    (∀ a, quadratic (R a) = Y a ⊗ₖ Q a) →
    let u := ∑ a, positionWeight p a * expect ρ (Y a ⊗ₖ B (key a))
    1 - τ ≤ (10 + 4 * Real.sqrt 3) * ((1 - u) / 2) ∧
      2455 * u ^ 2 + 3267 * u - 4378 ≤ 1920 * τ := by
  dsimp only
  let V (i : Fin 3) (x : Ω) := Y (i, x) ⊗ₖ B (key (i, x))
  let R := positionedHalfPair (V 0) (V 1) (V 2)
  intro hf
  change ∀ a, quadratic (R a) = Y a ⊗ₖ Q a at hf
  let P := positionWeight p
  let U (a : Fin 3 × Ω) := stateVector ρ (Y a ⊗ₖ (1 : Matrix m m ℂ))
  let Z (j : K) := stateVector ρ ((1 : Matrix n n ℂ) ⊗ₖ B j)
  let W (a : Fin 3 × Ω) := stateVector ρ ((1 : Matrix n n ℂ) ⊗ₖ Q a)
  let u := ∑ a, P a * expect ρ (Y a ⊗ₖ B (key a))
  let d := ∑ a, P a * expect ρ (quadratic (R a))
  let w := ∑ a, P a * expect ρ (quadratic (R a) ^ 2)
  have hV (i : Fin 3) (x : Ω) : (V i x).IsHermitian :=
    kronecker_hermitian _ _ (hY _) (hB _)
  have hv (i : Fin 3) (x : Ω) : V i x * V i x = 1 :=
    kronecker_reflection_square _ _ (hy _) (hb _)
  have hselect (a : Fin 3 × Ω) :
      byPosition (V 0 a.2) (V 1 a.2) (V 2 a.2) a.1 = Y a ⊗ₖ B (key a) := by
    rcases a with ⟨i, x⟩
    fin_cases i <;> rfl
  have hm := position_moment_bounds ρ p hp hp₁ (V 0) (V 1) (V 2)
    (hV 0) (hV 1) (hV 2) (hv 0) (hv 1) (hv 2)
  dsimp only at hm
  simp_rw [hselect] at hm
  change 3 * u ^ 2 - 1 ≤ 2 * d ∧ 64 * w ≤ 277 - 363 * u + 150 * d at hm
  have hw₁ : w ≤ 1 := position_fourth_le_one ρ p hp hp₁ (V 0) (V 1) (V 2)
    (hV 0) (hV 1) (hV 2) (hv 0) (hv 1) (hv 2)
  have hU (a : Fin 3 × Ω) : ‖U a‖ ^ 2 = 1 := by
    simp only [U, stateVector_norm_sq, (kronecker_hermitian _ _ (hY a) isHermitian_one).eq]
    rw [kronecker_reflection_square _ _ (hy a) (one_mul _), expect_one]
  have hZ (j : K) : ‖Z j‖ ^ 2 = 1 := by
    simp only [Z, stateVector_norm_sq, (kronecker_hermitian _ _ isHermitian_one (hB j)).eq]
    rw [kronecker_reflection_square _ _ (one_mul _) (hb j), expect_one]
  have hpair (a : Fin 3 × Ω) (A : Matrix m m ℂ) :
      ⟪U a, stateVector ρ ((1 : Matrix n n ℂ) ⊗ₖ A)⟫_ℝ = expect ρ (Y a ⊗ₖ A) := by
    simp only [U, stateVector_inner, (kronecker_hermitian _ _ (hY a) isHermitian_one).eq,
      ← mul_kronecker_mul, mul_one, one_mul]
  have hW (a : Fin 3 × Ω) : ‖W a‖ ^ 2 = expect ρ (quadratic (R a) ^ 2) := by
    dsimp only [W]
    rw [stateVector_norm_sq]
    simp only [(kronecker_hermitian _ _ isHermitian_one (hQ a)).eq,
      hf, pow_two, ← mul_kronecker_mul, one_mul, hy]
  exact comparison_from_row_moments P (fun a => div_nonneg (hp a.2) (by norm_num))
    key U W Z ((1-u)/2) u d w τ
    (by simp only [hU, mul_one, P, positionWeight_normalized p hp₁])
    (by simp only [hZ, mul_one, P, positionWeight_normalized p hp₁])
    (by simp only [Z, hpair, u]) (by simp only [W, hpair, d, hf])
    (by simp only [hW, w]) hw₁ hm.1 hτ hm.2 (by ring)

end Papers.LowTotalDegree.BCSHalting.ComparisonOperatorCauchy
