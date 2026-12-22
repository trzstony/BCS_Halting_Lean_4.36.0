module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Parameter choice for ALT Lemma 3.3. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.ALTResolventThresholdNumerics

theorem scale_energy (γ E : ℝ) (hγ : 0 < γ) (hE : E ≤ γ ^ 16) :
    (5288 / (γ ^ 2) ^ 4) * E ≤ 5288 * γ ^ 8 := by
  refine (mul_le_mul_of_nonneg_left hE (by positivity)).trans_eq ?_
  field_simp

theorem threshold_energy (γ T E q : ℝ) (hγ : 0 < γ) (hγ' : γ ≤ 1 / 4)
    (hT : 0 ≤ T) (hT' : T ≤ 1) (hE' : E ≤ 5288 * γ ^ 8)
    (hq : (2 * γ - γ) * q ≤ √(T / (2 * γ)) * √E) :
    q ≤ 73 * γ ^ 2 := by
  have hT'' : √(T / (2 * γ)) ≤ γ⁻¹ := by
    rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (inv_nonneg.mpr hγ.le),
      Real.sq_sqrt (by positivity)]
    have he : γ⁻¹ ^ 2 * (2 * γ) = 2 / γ := by field_simp
    rw [div_le_iff₀ (by positivity : 0 < 2 * γ), he, le_div_iff₀ hγ]
    nlinarith [mul_nonneg (sub_nonneg.mpr hT') hγ.le]
  have hE'' : √E ≤ 73 * γ ^ 4 := by
    refine (Real.sqrt_le_sqrt hE').trans ?_
    rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity : 0 ≤ 73 * γ ^ 4),
      Real.sq_sqrt (by positivity)]
    have h' : 5288 * γ ^ 8 ≤ (73 : ℝ)^2 * γ ^ 8 := by
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    simpa only [mul_pow, ← pow_mul] using h'
  have h := hq.trans (mul_le_mul hT'' hE'' (Real.sqrt_nonneg _) (inv_nonneg.mpr hγ.le))
  have he : γ⁻¹ * (73 * γ ^ 4) = γ * (73 * γ ^ 2) := by field_simp
  rw [show 2 * γ - γ = γ by ring, he] at h
  exact (mul_le_mul_iff_of_pos_left hγ).mp h

theorem overlap_coefficient (γ s : ℝ) (hγ : 0 < γ) (hs : γ ≤ s) :
    s⁻¹ * γ ^ 2 ≤ γ := by
  rw [inv_mul_eq_div, div_le_iff₀ (hγ.trans_le hs), pow_two]
  exact mul_le_mul_of_nonneg_left hs hγ.le

end Papers.LowTotalDegree.BCSHalting.ALTResolventThresholdNumerics
