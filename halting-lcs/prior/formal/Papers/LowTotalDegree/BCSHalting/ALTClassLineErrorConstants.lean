module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! One uniform scalar budget for the diagonal, high off-diagonal, and
low rectangular estimates of the actual class reconstruction. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTClassLineErrorConstants

theorem radius_le_sqrt (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) : ρ ≤ √ρ := by
  have hr : √ρ ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one, by simpa only [one_pow] using hρ'⟩
  calc
    ρ = (√ρ) ^ 2 := (Real.sq_sqrt hρ).symm
    _ ≤ √ρ := by
      simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg ρ)

theorem high_rectangle_constant (ρ : ℝ) (hρ : 0 ≤ ρ) (hSmall : ρ ≤ 1 / 2) :
    ρ + 56 * √ρ / (1 - ρ) ≤ 113 * √ρ := by
  have hR : ρ ≤ √ρ := radius_le_sqrt ρ hρ (by linarith)
  have hP : 0 < 1 - ρ := by linarith
  have hQ : 56 * √ρ / (1 - ρ) ≤ 112 * √ρ := by
    apply (div_le_iff₀ hP).mpr
    have h := mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) ≤ 1 - ρ by linarith)
      (show 0 ≤ 112 * √ρ by positivity)
    linarith only [h]
  linarith only [hR, hQ]

theorem diagonal_rectangle_constant (ρ σ t m : ℝ) (hρ : 0 ≤ ρ) (hSmall : ρ ≤ 1 / 2)
    (hσ : σ ≤ ρ ^ 4) (hm : 0 < m) (hRank : (1 - 3 * ρ) * m ≤ t) :
    σ + √(1 - t / m) ≤ 3 * √ρ := by
  have hρ' : ρ ≤ 1 := by linarith
  have hPow : ρ ^ 4 ≤ ρ := by
    simpa only [pow_one] using pow_le_pow_of_le_one hρ hρ' (show (1 : ℕ) ≤ 4 by decide)
  have hS : σ ≤ √ρ := (hσ.trans hPow).trans (radius_le_sqrt ρ hρ hρ')
  have hLoss : 1 - t / m ≤ 3 * ρ := by
    have h := (le_div_iff₀ hm).mpr hRank
    linarith only [h]
  have hRoot : √(1 - t / m) ≤ 2 * √ρ := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hρ]
    linarith only [hLoss, hρ]
  linarith only [hRoot, hS]

end Papers.LowTotalDegree.BCSHalting.ALTClassLineErrorConstants
