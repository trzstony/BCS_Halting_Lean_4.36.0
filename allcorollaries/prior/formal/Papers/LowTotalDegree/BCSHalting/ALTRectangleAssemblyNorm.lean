module

public import Papers.LowTotalDegree.BCSHalting.ALTRectangleOrthogonality
public import Papers.LowTotalDegree.BCSHalting.ALTProjectionThreshold
import Mathlib.Tactic

/-! Uniform local reconstruction errors sum without a block-count loss. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTRectangleAssemblyNorm

open Matrix ALTRectangleOrthogonality ALTProjectionThreshold
open scoped Matrix.Norms.Frobenius

variable {I J : Type} [Fintype I] [Fintype J]
local notation "M" => Matrix I I ℂ

theorem norm_sq_sum_of_trace (X : J → M)
    (h : ∀ i j, i ≠ j → ((X i)ᴴ * X j).trace = 0) :
    ‖∑ i, X i‖ ^ 2 = ∑ i, ‖X i‖ ^ 2 := by
  classical
  simp_rw [frobenius_sq_trace, Matrix.conjTranspose_sum]
  rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  rw [Matrix.mul_sum, Matrix.trace_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  intro j _ hne
  exact h i j hne.symm

theorem norm_sq_sum_rectangles (P : J → M) (hH : ∀ i, (P i)ᴴ = P i)
    (hP : ∀ i j, i ≠ j → P i * P j = 0)
    (X : J × J → M) (hL : ∀ a, P a.1 * X a = X a)
    (hR : ∀ a, X a * P a.2 = X a) :
    ‖∑ a, X a‖ ^ 2 = ∑ a, ‖X a‖ ^ 2 := by
  apply norm_sq_sum_of_trace
  intro a b hab
  exact trace_of_distinct_rectangles P hH hP (X b) (X a) _ _ _ _ hab.symm
    (hL b) (hR b) (hL a) (hR a)

theorem compare_sum (P : J → M) (hH : ∀ i, (P i)ᴴ = P i)
    (hP : ∀ i j, i ≠ j → P i * P j = 0)
    (F G : M →ₗ[ℂ] M) (X : J × J → M) (ε : ℝ) (hε : 0 ≤ ε)
    (hXL : ∀ a, P a.1 * X a = X a) (hXR : ∀ a, X a * P a.2 = X a)
    (hEL : ∀ a, P a.1 * (F (X a) - G (X a)) = F (X a) - G (X a))
    (hER : ∀ a, (F (X a) - G (X a)) * P a.2 = F (X a) - G (X a))
    (hLocal : ∀ a, ‖F (X a) - G (X a)‖ ≤ ε * ‖X a‖) :
    ‖F (∑ a, X a) - G (∑ a, X a)‖ ≤ ε * ‖∑ a, X a‖ := by
  have he : F (∑ a, X a) - G (∑ a, X a) = ∑ a, (F (X a) - G (X a)) := by
    simp only [map_sum, Finset.sum_sub_distrib]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hε (norm_nonneg _))).mp
  rw [he, norm_sq_sum_rectangles P hH hP _ hEL hER, mul_pow,
    norm_sq_sum_rectangles P hH hP X hXL hXR, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  rw [← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hε (norm_nonneg _))).mpr (hLocal a)

theorem sum_compressions (P : J → M) (X : M) :
    (∑ a : J × J, P a.1 * X * P a.2) = (∑ i, P i) * X * (∑ j, P j) := by
  rw [Fintype.sum_prod_type, Matrix.sum_mul, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ j, (P i * X) * P j) = (P i * X) * ∑ j, P j
  rw [Matrix.mul_sum]

set_option maxHeartbeats 650000 in
-- Expand the double block sum and infer both supported rectangle applications.
theorem compare_compression (P : J → M) (hH : ∀ i, (P i)ᴴ = P i)
    (hPid : ∀ i, P i * P i = P i) (hP : ∀ i j, i ≠ j → P i * P j = 0)
    (F G : M →ₗ[ℂ] M) (X : M) (ε : ℝ) (hε : 0 ≤ ε)
    (hLocal : ∀ i j : J, ∀ Y : M, P i * Y = Y → Y * P j = Y →
      P i * (F Y - G Y) = F Y - G Y ∧ (F Y - G Y) * P j = F Y - G Y ∧
        ‖F Y - G Y‖ ≤ ε * ‖Y‖) :
    ‖F ((∑ i, P i) * X * (∑ j, P j)) - G ((∑ i, P i) * X * (∑ j, P j))‖ ≤
      ε * ‖(∑ i, P i) * X * (∑ j, P j)‖ := by
  let Z (a : J × J) := P a.1 * X * P a.2
  have hL (a : J × J) : P a.1 * Z a = Z a := by
    dsimp only [Z]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPid]
  have hR (a : J × J) : Z a * P a.2 = Z a := by
    dsimp only [Z]
    rw [Matrix.mul_assoc (P a.1 * X), hPid]
  rw [← sum_compressions P X]
  exact compare_sum P hH hP F G Z ε hε hL hR
    (fun a => (hLocal a.1 a.2 _ (hL a) (hR a)).1)
    (fun a => (hLocal a.1 a.2 _ (hL a) (hR a)).2.1)
    (fun a => (hLocal a.1 a.2 _ (hL a) (hR a)).2.2)

end Papers.LowTotalDegree.BCSHalting.ALTRectangleAssemblyNorm
