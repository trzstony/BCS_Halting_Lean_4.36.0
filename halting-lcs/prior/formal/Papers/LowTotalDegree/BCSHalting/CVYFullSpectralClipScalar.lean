module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! The quartic clipping polynomial in the CVY coefficient-one spectral slice. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYFullSpectralClipScalar

def clip (a : ℝ) : ℝ := 2 * a ^ 2 - a ^ 4

def surplus (a : ℝ) : ℝ := a ^ 2 * (1 - a ^ 2)

theorem clip_eq (a : ℝ) : clip a = a ^ 2 + surplus a := by
  unfold clip surplus
  ring

theorem square_le_one {a : ℝ} (h₀ : 0 ≤ a) (h₁ : a ≤ 1) : a ^ 2 ≤ 1 := by
  calc
    a ^ 2 ≤ (1 : ℝ) ^ 2 := (sq_le_sq₀ h₀ zero_le_one).mpr h₁
    _ = 1 := by norm_num

theorem surplus_nonneg {a : ℝ} (h₀ : 0 ≤ a) (h₁ : a ≤ 1) : 0 ≤ surplus a :=
  mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (square_le_one h₀ h₁))

theorem clip_nonneg {a : ℝ} (h₀ : 0 ≤ a) (h₁ : a ≤ 1) : 0 ≤ clip a := by
  rw [clip_eq]
  exact add_nonneg (sq_nonneg _) (surplus_nonneg h₀ h₁)

theorem clip_le_one (a : ℝ) : clip a ≤ 1 := by
  unfold clip
  nlinarith only [sq_nonneg (1 - a ^ 2)]

theorem clip_le_two_square (a : ℝ) : clip a ≤ 2 * a ^ 2 := by
  unfold clip
  exact sub_le_self _ (by positivity)

/-- The exact CVY Taylor estimate, without introducing derivatives.
The quartic remainder factors into a quadratic times a scalar in `[-4, 2]`. -/
theorem clip_difference {a b : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1) :
    |clip a - clip b| ≤ 4 * a * √(1 - a ^ 2) * |a - b| + 4 * |a - b| ^ 2 := by
  let c : ℝ := 1 - a ^ 2
  let K : ℝ := 2 - (b ^ 2 + 2 * a * b + 3 * a ^ 2)
  have ha2 := square_le_one ha₀ ha₁
  have hb2 := square_le_one hb₀ hb₁
  have hc : 0 ≤ c := sub_nonneg.mpr ha2
  have hcs : c ≤ √c := by
    apply (sq_le_sq₀ hc (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hc]
    have hc₁ : c ≤ 1 := sub_le_self _ (sq_nonneg _)
    nlinarith only [mul_nonneg hc (sub_nonneg.mpr hc₁)]
  have hab₀ := mul_nonneg ha₀ hb₀
  have hab₁ : a * b ≤ 1 := (mul_le_mul ha₁ hb₁ hb₀ zero_le_one).trans_eq (by norm_num)
  have hK : |K| ≤ 4 := by
    apply abs_le.mpr
    dsimp only [K]
    constructor <;> nlinarith only [ha2, hb2, hab₀, hab₁, sq_nonneg a, sq_nonneg b]
  rw [abs_sub_comm]
  have hExpansion : clip b - clip a = 4 * a * c * (b - a) + (b - a) ^ 2 * K := by
    unfold clip c K
    ring
  rw [hExpansion]
  apply (abs_add_le _ _).trans
  rw [abs_mul (4 * a * c) (b - a), abs_mul ((b - a) ^ 2) K,
    abs_of_nonneg (by positivity : 0 ≤ 4 * a * c),
    abs_of_nonneg (sq_nonneg (b - a)), ← sq_abs (b - a), abs_sub_comm b a]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcs (by positivity)) (abs_nonneg _))
    (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hK (sq_nonneg |a - b|))

end Papers.LowTotalDegree.BCSHalting.CVYFullSpectralClipScalar
