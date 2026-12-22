module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-! CVY's laziness and mean-transfer energy estimates on a real Hilbert space.
The norm drop follows from the parallelogram identity, without choosing
a spectral basis for the walk itself. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYFullLazyWalkEnergy

open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
local notation "Op" => (H →ₗ[ℝ] H)

def Contractive (T : Op) : Prop := ∀ x, ‖T x‖ ≤ ‖x‖

def energy (T : Op) (x : H) : ℝ := ⟪x, x - T x⟫_ℝ

def mix (M L : Op) : Op := (1 / 2 : ℝ) • (M + L)

def lazy (M L : Op) : Op := (1 / 2 : ℝ) • (LinearMap.id + mix M L)

theorem mix_apply (M L : Op) (x : H) :
    mix M L x = (1 / 2 : ℝ) • (M x + L x) := rfl

theorem lazy_apply (M L : Op) (x : H) :
    lazy M L x = (1 / 2 : ℝ) • (x + mix M L x) := rfl

theorem mix_contract (M L : Op) (hM : Contractive M) (hL : Contractive L) :
    Contractive (mix M L) := by
  intro x
  rw [mix_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1/2 : ℝ))]
  linarith only [norm_add_le (M x) (L x), hM x, hL x]

theorem energy_split (M L : Op) (x : H) :
    energy (lazy M L) x = (energy M x + energy L x) / 4 := by
  simp only [energy, lazy_apply, mix_apply, inner_sub_right, real_inner_smul_right,
    inner_add_right, real_inner_self_eq_norm_sq]
  ring

theorem energy_bounds (T : Op) (hT : Contractive T) (x : H) :
    0 ≤ energy T x ∧ energy T x ≤ 2 * ‖x‖ ^ 2 := by
  have h := (abs_real_inner_le_norm x (T x)).trans
    (mul_le_mul_of_nonneg_left (hT x) (norm_nonneg _))
  rw [← pow_two] at h
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  simp only [energy, inner_sub_right, real_inner_self_eq_norm_sq]
  constructor <;> linarith only [h₁, h₂]

theorem squared_norm_drop (M L : Op) (hM : Contractive M) (hL : Contractive L)
    (x : H) : energy (lazy M L) x ≤ ‖x‖ ^ 2 - ‖lazy M L x‖ ^ 2 := by
  have h := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (mix_contract M L hM hL x)
  simp only [energy, lazy_apply, inner_sub_right, real_inner_smul_right, inner_add_right,
    real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)), mul_pow, norm_add_sq_real]
  linarith only [h]

theorem energy_add_le (T : Op) (hT : Contractive T) (x y : H) :
    energy T (x + y) ≤ 2 * energy T x + 2 * energy T y := by
  have heq : energy T (x + y) + energy T (x - y) = 2 * energy T x + 2 * energy T y := by
    simp only [energy, map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right]
    ring
  rw [← heq]
  exact le_add_of_nonneg_right (energy_bounds T hT (x - y)).1

/-- Once the expander gap is supplied on the matrix-list space, the
variance and entrywise energy of its mean incur exactly the stated factors. -/
theorem mean_energy (M L : Op) (hM : Contractive M) (hL : Contractive L)
    (x y : H) (g : ℝ) (hg : 0 < g) (hGap : g * ‖x - y‖ ^ 2 ≤ energy M x) :
    ‖x - y‖ ^ 2 ≤ 4 * energy (lazy M L) x / g ∧
      energy L y ≤ 8 * energy (lazy M L) x + 4 * ‖x - y‖ ^ 2 := by
  have hSplit := energy_split M L x
  have hPosM := (energy_bounds M hM x).1
  have hPosL := (energy_bounds L hL x).1
  constructor
  · apply (le_div_iff₀ hg).2
    linarith only [hSplit, hPosL, hGap]
  · have hs := energy_add_le L hL x (y - x)
    rw [show x + (y - x) = y by abel] at hs
    have hb := (energy_bounds L hL (y - x)).2
    rw [norm_sub_rev] at hb
    linarith only [hSplit, hPosM, hs, hb]

end Papers.LowTotalDegree.BCSHalting.CVYFullLazyWalkEnergy
