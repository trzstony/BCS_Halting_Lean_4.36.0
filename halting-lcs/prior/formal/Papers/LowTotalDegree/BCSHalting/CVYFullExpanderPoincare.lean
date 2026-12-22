module

public import CslibFrontier.Foundations.Combinatorics.Expander.Existence
import Mathlib.Tactic

/-! The CVY constant-gap walk estimate, first on a real coordinate and then
summed over all coordinates of a real finite array. The pinned rotation map
has bounded row support (120 slots) and gap at least 1/360000. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYFullExpanderPoincare

open Finset Cslib
open scoped BigOperators

variable {I K J : Type} [Fintype I] [Nonempty I] [Fintype K] [Nonempty K] [Fintype J]

theorem scalar_poincare (R : RotationMap I K) (g : ℝ)
    (hGap : R.spectralExpansion ≤ 1 - g) (f : I → ℝ) :
    g * (𝔼 i, (f i - (𝔼 t, f t)) ^ 2) ≤ 𝔼 i, f i * (f i - R.walk f i) := by
  let m := 𝔼 i, f i
  let x (i : I) := f i - m
  have hx : (𝔼 i, x i) = 0 := by
    simp only [x, expect_sub_distrib, Fintype.expect_const, m, sub_self]
  have hWx (i : I) : R.walk x i = R.walk f i - m := by
    change R.walk (f - (fun _ => m)) i = _
    simp only [map_sub, Pi.sub_apply, RotationMap.walk_const]
  have hDif : (𝔼 i, (x i - R.walk x i)) = 0 := by
    rw [expect_sub_distrib, R.expect_walk, sub_self]
  have hEn : (𝔼 i, f i * (f i - R.walk f i)) = 𝔼 i, x i * (x i - R.walk x i) := by
    have hh (i : I) :
        f i * (f i - R.walk f i) = x i * (x i - R.walk x i) + m * (x i - R.walk x i) := by
      rw [hWx]
      dsimp only [x]
      ring
    simp only [hh, expect_add_distrib, ← mul_expect, hDif, mul_zero, add_zero]
  have hPos : 0 ≤ (𝔼 i, x i ^ 2) := Finset.expect_nonneg fun _ _ => sq_nonneg _
  have hCor := (le_abs_self _).trans
    ((R.abs_expect_mul_walk_le hx).trans (mul_le_mul_of_nonneg_right hGap hPos))
  rw [hEn]
  change g * (𝔼 i, x i ^ 2) ≤ _
  simp only [mul_sub, ← pow_two, expect_sub_distrib]
  linarith only [hCor]

theorem array_poincare (R : RotationMap I K) (g : ℝ)
    (hGap : R.spectralExpansion ≤ 1 - g) (f : I → J → ℝ) :
    g * (𝔼 i, ∑ j, (f i j - (𝔼 t, f t j)) ^ 2) ≤
      𝔼 i, ∑ j, f i j * (f i j - R.walk (fun t => f t j) i) := by
  rw [Finset.expect_sum_comm, Finset.expect_sum_comm, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => scalar_poincare R g hGap (fun t => f t j)

theorem expander_array_poincare (f : I → J → ℝ) :
    (1 / 360000 : ℝ) * (𝔼 i, ∑ j, (f i j - (𝔼 t, f t j)) ^ 2) ≤
      𝔼 i, ∑ j, f i j * (f i j - (RotationMap.expander I).walk (fun t => f t j) i) :=
  array_poincare _ _ (RotationMap.spectralExpansion_expander_le I) f

end Papers.LowTotalDegree.BCSHalting.CVYFullExpanderPoincare
