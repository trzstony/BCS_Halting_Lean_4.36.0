module

public import Papers.LowTotalDegree.BCSHalting.WeightedMarkovEnergy
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! Bounds for the complex Dirichlet form of the actual reversible
weighted walks. No finite spectral gap or equality of atom weights is used. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.WeightedInvariant

open Finset
open scoped BigOperators

variable {X : Type} [Fintype X]

def massSq (μ : X → ℝ) (f : X → ℂ) : ℝ := ∑ x, μ x * ‖f x‖ ^ 2

def dirichletSq (w : X → X → ℝ) (f : X → ℂ) : ℝ :=
  (∑ x, ∑ y, w x y * ‖f x - f y‖ ^ 2) / 2

theorem massSq_nonneg (μ : X → ℝ) (f : X → ℂ) (hμ : ∀ x, 0 ≤ μ x) : 0 ≤ massSq μ f :=
  sum_nonneg fun x _ => mul_nonneg (hμ x) (sq_nonneg _)

theorem dirichletSq_nonneg (w : X → X → ℝ) (f : X → ℂ) (hw : ∀ x y, 0 ≤ w x y) :
    0 ≤ dirichletSq w f :=
  div_nonneg (sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (hw x y) (sq_nonneg _))
    (by norm_num)

theorem massSq_zero (μ : X → ℝ) : massSq μ 0 = 0 := by simp [massSq]

theorem dirichletSq_const (w : X → X → ℝ) (a : ℂ) :
    dirichletSq w (fun _ => a) = 0 := by simp [dirichletSq]

theorem massSq_star (μ : X → ℝ) (f : X → ℂ) : massSq μ (star f) = massSq μ f := by
  simp only [massSq, Pi.star_apply, norm_star]

theorem dirichletSq_star (w : X → X → ℝ) (f : X → ℂ) :
    dirichletSq w (star f) = dirichletSq w f := by
  simp only [dirichletSq, Pi.star_apply, ← star_sub, norm_star]

theorem massSq_smul (μ : X → ℝ) (f : X → ℂ) (a : ℂ) :
    massSq μ (a • f) = ‖a‖ ^ 2 * massSq μ f := by
  simp only [massSq, Pi.smul_apply, norm_smul, mul_pow, mul_sum]
  exact sum_congr rfl (fun x _ => by ring)

theorem dirichletSq_smul (w : X → X → ℝ) (f : X → ℂ) (a : ℂ) :
    dirichletSq w (a • f) = ‖a‖ ^ 2 * dirichletSq w f := by
  simp only [dirichletSq, Pi.smul_apply, ← smul_sub, norm_smul, mul_pow, ← mul_div_assoc, mul_sum]
  exact congrArg (fun t : ℝ => t / 2)
    (sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring)

private theorem norm_add_sq (z t : ℂ) :
    ‖z + t‖ ^ 2 ≤ 2 * (‖z‖ ^ 2 + ‖t‖ ^ 2) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le z t) 2
  nlinarith [sq_nonneg (‖z‖ - ‖t‖)]

theorem massSq_add_le (μ : X → ℝ) (f g : X → ℂ) (hμ : ∀ x, 0 ≤ μ x) :
    massSq μ (f + g) ≤ 2 * (massSq μ f + massSq μ g) := by
  simp only [massSq, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun x _ => ?_
  calc
    μ x * ‖f x + g x‖ ^ 2 ≤ μ x * (2 * (‖f x‖ ^ 2 + ‖g x‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (norm_add_sq _ _) (hμ x)
    _ = _ := by ring

theorem dirichletSq_add_le (w : X → X → ℝ) (f g : X → ℂ) (hw : ∀ x y, 0 ≤ w x y) :
    dirichletSq w (f + g) ≤ 2 * (dirichletSq w f + dirichletSq w g) := by
  simp only [dirichletSq, ← add_div, ← mul_div_assoc, ← sum_add_distrib, mul_sum]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  change w x y * ‖(f x + g x) - (f y + g y)‖ ^ 2 ≤ _
  rw [show f x + g x - (f y + g y) = (f x - f y) + (g x - g y) by abel]
  calc
    _ ≤ w x y * (2 * (‖f x - f y‖ ^ 2 + ‖g x - g y‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (norm_add_sq _ _) (hw x y)
    _ = _ := by ring

theorem massSq_mul_le_left (μ : X → ℝ) (f g : X → ℂ) (hμ : ∀ x, 0 ≤ μ x)
    (A : ℝ) (hA : ∀ x, ‖f x‖ ≤ A) :
    massSq μ (f * g) ≤ A ^ 2 * massSq μ g := by
  simp only [massSq, Pi.mul_apply, norm_mul, mul_pow, mul_sum]
  refine sum_le_sum fun x _ => ?_
  calc
    _ = (μ x * ‖g x‖ ^ 2) * ‖f x‖ ^ 2 := by ring
    _ ≤ (μ x * ‖g x‖ ^ 2) * A ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hA x) 2)
        (mul_nonneg (hμ x) (sq_nonneg _))
    _ = _ := by ring

/-- The bounded product of two asymptotically invariant sequences is
asymptotically invariant; this is the coordinate estimate. -/
theorem dirichletSq_mul_le (w : X → X → ℝ) (f g : X → ℂ) (hw : ∀ x y, 0 ≤ w x y)
    (A B : ℝ) (hA : ∀ x, ‖f x‖ ≤ A) (hB : ∀ x, ‖g x‖ ≤ B) :
    dirichletSq w (f * g) ≤ 2 * (A ^ 2 * dirichletSq w g + B ^ 2 * dirichletSq w f) := by
  simp only [dirichletSq, Pi.mul_apply, ← mul_div_assoc, ← add_div, ← sum_add_distrib, mul_sum]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  have he : f x * g x - f y * g y =
      f x * (g x - g y) + (f x - f y) * g y := by ring
  rw [he]
  calc
    _ ≤ w x y * (2 * (‖f x * (g x - g y)‖ ^ 2 + ‖(f x - f y) * g y‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (norm_add_sq _ _) (hw x y)
    _ ≤ w x y * (2 * (A ^ 2 * ‖g x - g y‖ ^ 2 + ‖f x - f y‖ ^ 2 * B ^ 2)) := by
      simp only [norm_mul, mul_pow]
      gcongr
      · exact hw _ _
      · exact hA x
      · exact hB y
    _ = _ := by ring

/-- Energy is controlled by twice the squared weighted L² norm. -/
theorem dirichletSq_le_massSq (w : X → X → ℝ) (μ : X → ℝ) (f : X → ℂ)
    (hw : ∀ x y, 0 ≤ w x y) (hSymm : ∀ x y, w x y = w y x)
    (hRow : ∀ x, ∑ y, w x y = μ x) :
    dirichletSq w f ≤ 2 * massSq μ f := by
  have hL : (∑ x, ∑ y, w x y * ‖f x‖ ^ 2) = massSq μ f := by
    simp only [massSq, ← sum_mul, hRow]
  have hR : (∑ x, ∑ y, w x y * ‖f y‖ ^ 2) = massSq μ f := by
    rw [sum_comm]
    simp only [← hSymm, ← sum_mul, hRow, massSq]
  have hP (x y : X) : ‖f x - f y‖ ^ 2 ≤ 2 * (‖f x‖ ^ 2 + ‖f y‖ ^ 2) := by
    simpa only [sub_eq_add_neg, norm_neg] using norm_add_sq (f x) (-f y)
  calc
    _ ≤ (∑ x, ∑ y, (2 * (w x y * ‖f x‖ ^ 2 + w x y * ‖f y‖ ^ 2))) / 2 := by
      unfold dirichletSq
      apply div_le_div_of_nonneg_right _ (by norm_num)
      refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      exact (mul_le_mul_of_nonneg_left (hP x y) (hw x y)).trans_eq (by ring)
    _ = _ := by
      simp only [← mul_sum, sum_add_distrib, hL, hR]
      ring

end Papers.LowTotalDegree.BCSHalting.WeightedInvariant
