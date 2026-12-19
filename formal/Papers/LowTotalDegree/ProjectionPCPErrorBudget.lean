module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! The constants in the two stages of the projection-game reduction.
The hypotheses refer to the measured disagreements in the paper; this
file does not assert the operator or sampler transfers producing them. -/
@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPErrorBudget

theorem inner_field_budget {K e e₁ e₂ e₃ : ℝ} (hK : 1 ≤ K) (he : 0 ≤ e)
    (h₁ : 0 ≤ e₁) (h₂ : 0 ≤ e₂) (h₃ : 0 ≤ e₃) (hSum : e₁ + e₂ + e₃ = 3 * e) :
    6 * (e₂ + 2 * K * e₁) ≤ 36 * K * e ∧
    3 * (K * e₁ + 36 * K * e + e₃) ≤ 126 * K * e ∧
    e₂ + 36 * K * e + K * e₁ ≤ 39 * K * e := by
  have hk0 : 0 ≤ K := zero_le_one.trans hK
  have hWeighted : K * (e₁ + e₂ + e₃) = 3 * (K * e) := by rw [hSum]; ring
  have hTwo : 0 ≤ (2 * K - 1) * e₂ := mul_nonneg (by linarith) h₂
  have hThree : 0 ≤ K * e₃ := mul_nonneg hk0 h₃
  have hTwo' : 0 ≤ (K - 1) * e₂ := mul_nonneg (sub_nonneg.mpr hK) h₂
  have hThree' : 0 ≤ (K - 1) * e₃ := mul_nonneg (sub_nonneg.mpr hK) h₃
  have hOne : 0 ≤ K * e₁ := mul_nonneg hk0 h₁
  have hTwo'' : 0 ≤ K * e₂ := mul_nonneg hk0 h₂
  have hE : 0 ≤ K * e := mul_nonneg hk0 he
  constructor
  · nlinarith only [hWeighted, hTwo, hThree]
  · constructor
    · nlinarith only [hWeighted, hTwo'', hThree', hE]
    · nlinarith only [hWeighted, hTwo', hThree]

theorem outer_field_budget {K e : ℝ} (hK : 1 ≤ K) (he : 0 ≤ e) :
    3 * (252 * K * e + 504 * K ^ 2 * e) ≤ 2268 * K ^ 2 * e ∧
    2 * (39 * K * e) + 4536 * K ^ 2 * e ≤ 5000 * K ^ 2 * e := by
  have hKe : 0 ≤ K * e := mul_nonneg (zero_le_one.trans hK) he
  have hE : 0 ≤ K ^ 2 * e := mul_nonneg (sq_nonneg K) he
  have hUp := mul_nonneg (sub_nonneg.mpr hK) hKe
  constructor <;> nlinarith only [hE, hUp]

theorem occurrence_bit_budget {K ζ : ℝ} (hK : 1 ≤ K) (hζ : 0 ≤ ζ) :
    3 * (9 * ζ + 24 * K * ζ + 12 * K * ζ) ≤ 135 * K * ζ ∧
    3 * (6 * K * ζ + 135 * K * ζ + 9 * ζ) ≤ 450 * K * ζ := by
  have hUp := mul_nonneg (sub_nonneg.mpr hK) hζ
  constructor <;> nlinarith only [hUp]

theorem field_answer_bit_budget {K ζ : ℝ} (hK : 1 ≤ K) (hζ : 0 ≤ ζ) :
    let B := 3 * (3 + 450 + 6) * K * ζ
    12 * B + 6 * K * ζ + 6 * (6 * K * ζ + 4 * B) ≤ 10 ^ (5 : ℕ) * K * ζ := by
  have hKζ := mul_nonneg (zero_le_one.trans hK) hζ
  dsimp only
  nlinarith only [hKζ]

end Papers.LowTotalDegree.ProjectionPCPErrorBudget
