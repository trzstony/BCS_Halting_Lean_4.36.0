module

public import Papers.LowTotalDegree.BCSHalting.CenterRankExpectationTransport
public import Papers.LowTotalDegree.BCSHalting.NormalizedBlockGap
public import Papers.LowTotalDegree.BCSHalting.BlockPolarDefect
public import Papers.LowTotalDegree.BCSHalting.ALTNormalizedCoarea
import Mathlib.Tactic

/-! Transport the two ambient commutant estimates to normalized retained
corners with the same Dirichlet coefficient. The only new slack is the
sum of generator edits, independent of the number of corners. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterRankExpectationLocalize
open Matrix Finset BlockDiagonalGap UniformWordProjections CornerWordTransport
open BlockPolarDefect EffectiveMatrixSOS UniformWordMatrix SlofstraSixRows
open ALTNormalizedCoarea ALTMatrixCoarea
open scoped Matrix.Norms.Frobenius ComplexOrder BigOperators

variable {I J Y S : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype J] [DecidableEq J] [Fintype Y] [Fintype S] [Nonempty S]
local notation "M" => Matrix I I ℂ
local notation "D" => (Fintype.card I : ℝ)

def cost (U V : S → unitary M) : ℝ := 8 * ∑ s, hsDistance (U s) (V s)

omit [Nonempty S] in
theorem energy_compare (U V : S → unitary M) (X : M)
    (hXl : (1 - Xᴴ * X).PosSemidef) (hXr : (1 - X * Xᴴ).PosSemidef) :
    |energy U X / D - energy V X / D| ≤ cost U V := by
  have hD : 0 < D := by positivity
  have hE (W : S → unitary M) :
      energy W X / D = ∑ s, ‖derivative (W s : M) X‖ ^ 2 := by
    unfold energy
    simp only [norm_derivative, div_pow, Real.sq_sqrt hD.le, Finset.sum_div]
  rw [hE, hE, ← sum_sub_distrib]
  calc
    _ ≤ ∑ s, |‖derivative (U s : M) X‖ ^ 2 - ‖derivative (V s : M) X‖ ^ 2| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ s, 8 * hsDistance (U s) (V s) :=
      sum_le_sum fun s _ => commutator_squared_perturbation (U s) (V s) X hXl hXr
    _ = _ := by rw [cost, mul_sum]

omit [Nonempty S] in
theorem localize_after_edit (n r : J → ℕ)
    (T : Matrix (Σ j, Fin (n j) × Fin (r j)) (Σ j, Fin (n j) × Fin (r j)) ℂ ≃⋆ₐ[ℂ] M)
    {q : Y → M} (hq : Partition q)
    (hMem : ∀ y, q y ∈ CenterRankClassAlgebra.rankAlgebra n r T)
    (v : (s : S) → (y : Y) → CornerUnitary (q y)) (U V : S → unitary M)
    (hV : ∀ s, (V s : M) = ∑ y, (v s y).val)
    (C β₁ β₂ : ℝ) (hC : 0 ≤ C)
    (hglobal₁ : ∀ X : M, (1 - Xᴴ * X).PosSemidef → (1 - X * Xᴴ).PosSemidef →
      ‖X - CenterRankExpectation.ambient n r T X‖ ^ 2 / D ≤ C * (energy U X / D) + β₁)
    (hglobal₂ : ∀ X : M, (1 - Xᴴ * X).PosSemidef → (1 - X * Xᴴ).PosSemidef →
      CenterRankExpectation.ambient n r T X = X → energy U X / D ≤ β₂) :
    let rank (y : Y) := (q y).trace.re
    ∃ ρ : Y → ℝ, (∀ y, 0 ≤ ρ y) ∧
      (∑ y, (rank y / D) * ρ y) ≤ (β₁ + C * cost U V) + (β₂ + cost U V) ∧
      (∀ y, 0 < rank y → ∀ X : LocalContraction (q y),
        ‖(X : M) - CenterRankExpectation.ambient n r T X‖ ^ 2 / rank y ≤
          C * (dirichlet v y X / rank y) + ρ y) ∧
      ∀ y, 0 < rank y → ∀ X : LocalContraction (q y),
        CenterRankExpectation.ambient n r T X = (X : M) → dirichlet v y X / rank y ≤ ρ y := by
  have he (X : M) : energy V X = globalDirichlet v X := by
    unfold energy globalDirichlet
    simp only [hV]
  apply NormalizedBlockGap.localize_normalized hq v (CenterRankExpectation.ambient n r T)
  · intro y X hx
    rw [← CenterRankExpectation.ambient_right_support n r T _ _ (hMem y), hx]
  · intro X hXl hXr
    have hc := (abs_le.mp (energy_compare U V X hXl hXr)).2
    rw [he] at hc
    have hU : energy U X / D ≤ globalDirichlet v X / D + cost U V :=
      sub_le_iff_le_add'.mp hc
    exact (hglobal₁ X hXl hXr).trans (by
      have hm := mul_le_mul_of_nonneg_left hU hC
      rw [mul_add] at hm
      linarith)
  · intro X hXl hXr hX
    have hc := (abs_le.mp (energy_compare U V X hXl hXr)).1
    rw [he] at hc
    linarith [hglobal₂ X hXl hXr hX]

end Papers.LowTotalDegree.BCSHalting.CenterRankExpectationLocalize
