module

public import Papers.LowTotalDegree.BCSHalting.ALTDiagonalPowers
public import Papers.LowTotalDegree.BCSHalting.ALTUniformSmoothing
public import Papers.LowTotalDegree.BCSHalting.ALTTracialEnergy
import Mathlib.Tactic

/-! Uniform bounds for the two concrete smoothing errors on coordinate
contractions, before upgrading their ultrafilter limits. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTSmoothingControl

open Filter Matrix ALTMatrixCoarea ALTNormalizedCoarea ALTEnergyVectors
open ALTDiagonalPowers ALTMatrixSmoothing ALTUniformSmoothing ALTSmoothingBounds
open TracialMatrixQuotient EffectiveMatrixSOS SlofstraSixRows
open scoped Matrix.Norms.Frobenius

variable {k : Type} [Fintype k] [Nonempty k]

theorem energyVec_le_norm {n : Type} [Fintype n] [DecidableEq n]
    (U : k → unitary (Matrix n n ℂ)) (X : Matrix n n ℂ) :
    ‖energyVec U X‖ ≤ ‖normalizedVec X‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), energyVec_norm_sq, norm_normalizedVec,
    div_pow, Real.sq_sqrt (by positivity : 0 ≤ (Fintype.card n : ℝ))]
  have hA (g : k) : ‖(U g : Matrix n n ℂ) * X - X * (U g : Matrix n n ℂ)‖ ^ 2 ≤
      4 * ‖X‖ ^ 2 := by
    have h := norm_sub_le ((U g : Matrix n n ℂ) * X) (X * (U g : Matrix n n ℂ))
    rw [frobenius_unitary_mul, frobenius_mul_unitary] at h
    have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
    nlinarith only [hh]
  have hS : energy U X ≤ (4 * (Fintype.card k : ℝ)) * ‖X‖ ^ 2 := by
    unfold energy
    calc
      _ ≤ ∑ _ : k, 4 * ‖X‖ ^ 2 := Finset.sum_le_sum fun g _ => hA g
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hK : 0 < 4 * (Fintype.card k : ℝ) := by positivity
  unfold normalizedEnergy denom
  refine (div_le_div_of_nonneg_right hS (by positivity)).trans_eq ?_
  exact mul_div_mul_left _ _ hK.ne'

theorem power_test_norm_le (dim : ℕ → ℕ) (U : k → ALTTracialTransition.Units dim)
    (d i : ℕ) (X : Test dim i) :
    norm₂ dim i ((transition (fun g => U g i) ^ d) X.1) ≤ 1 :=
  (div_le_div_of_nonneg_right (power_norm_le _ _ _) (Real.sqrt_nonneg _)).trans
    (test_norm_le dim i X)

theorem residualVec_norm (dim : ℕ → ℕ) (i : ℕ)
    (Φ : M dim i →ₗ[ℂ] M dim i) (X : M dim i) :
    ‖residualVec Φ X‖ = norm₂ dim i (Φ X - X) := by
  simp only [residualVec, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    norm_normalizedVec, Fintype.card_fin, norm₂]

omit [Nonempty k] in
theorem gapEnergyVec_norm {n : Type} [Fintype n] [DecidableEq n]
    (U : k → unitary (Matrix n n ℂ)) (κ : ℝ) (hκ : 0 ≤ κ) (X : Matrix n n ℂ) :
    ‖gapEnergyVec U κ X‖ = √(normalizedEnergy U X / κ) := by
  rw [← gapEnergyVec_norm_sq U κ hκ X, Real.sqrt_sq (norm_nonneg _)]

omit [Nonempty k] in
theorem energyVec_norm {n : Type} [Fintype n] [DecidableEq n]
    (U : k → unitary (Matrix n n ℂ)) (X : Matrix n n ℂ) :
    ‖energyVec U X‖ = √(normalizedEnergy U X) := by
  rw [← energyVec_norm_sq U X, Real.sqrt_sq (norm_nonneg _)]

theorem power_controlError_le_two (dim : ℕ → ℕ) (U : k → ALTTracialTransition.Units dim)
    (d i : ℕ) (κ : ℝ) (X : Test dim i) :
    controlError (fun g => U g i) (transition (fun g => U g i) ^ d) κ X.1 ≤ 2 := by
  unfold controlError
  apply max_le
  · have h := div_le_div_of_nonneg_right
      (norm_sub_le ((transition (fun g => U g i) ^ d) X.1) X.1)
      (Real.sqrt_nonneg (dim i))
    rw [add_div] at h
    rw [residualVec_norm dim i]
    change norm₂ dim i ((transition (fun g => U g i) ^ d) X.1 - X.1) ≤
      norm₂ dim i ((transition (fun g => U g i) ^ d) X.1) + norm₂ dim i X.1 at h
    linarith only [h, power_test_norm_le dim U d i X, test_norm_le dim i X,
      norm_nonneg (gapEnergyVec (fun g => U g i) κ X.1)]
  · have h := energyVec_le_norm (fun g => U g i) ((transition (fun g => U g i) ^ d) X.1)
    rw [norm_normalizedVec, Fintype.card_fin] at h
    exact h.trans ((power_test_norm_le dim U d i X).trans (by norm_num : (1 : ℝ) ≤ 2))

end Papers.LowTotalDegree.BCSHalting.ALTSmoothingControl
