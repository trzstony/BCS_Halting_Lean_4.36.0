module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic

/-! Exact phase-free distance between the projections onto two unit lines.
The complementary decomposition gives coefficient one without a choice of
phase or a 2×2 spectral computation. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTPhaseFreeLineReplacement

open InnerProductSpace ContinuousLinearMap
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
local notation "⟪" x ", " y "⟫" => inner ℂ x y

abbrev line (u : H) : H →L[ℂ] H := rankOne ℂ u u

theorem line_residual_inner (u x : H) (hu : ‖u‖ = 1) :
    ⟪u, x - line u x⟫ = 0 := by
  simp only [line, rankOne_apply, inner_sub_right, inner_smul_right,
    inner_self_eq_norm_sq_to_K, hu, one_pow, RCLike.ofReal_one, mul_one, sub_self]

theorem line_pythagoras (u x : H) (hu : ‖u‖ = 1) :
    ‖x‖ ^ 2 = ‖line u x‖ ^ 2 + ‖x - line u x‖ ^ 2 := by
  have h : ⟪line u x, x - line u x⟫ = 0 := by
    change ⟪⟪u, x⟫ • u, x - line u x⟫ = 0
    rw [inner_smul_left, line_residual_inner u x hu, mul_zero]
  have he := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h
  simpa only [add_sub_cancel, pow_two] using he

theorem line_residual_symmetric (u v : H) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖u - line v u‖ = ‖v - line u v‖ := by
  have h₁ := line_pythagoras v u hv
  have h₂ := line_pythagoras u v hu
  have he : ‖line v u‖ = ‖line u v‖ := by
    simp only [line, rankOne_apply, norm_smul, hu, hv, mul_one]
    rw [← inner_conj_symm u v, RCLike.norm_conj]
  rw [hu, he] at h₁
  rw [hv] at h₂
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith only [h₁, h₂])

theorem line_difference_le_residual (u v : H) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖line u - line v‖ ≤ ‖v - line u v‖ := by
  let s := ‖v - line u v‖
  have hs : 0 ≤ s := norm_nonneg _
  apply (line u - line v).opNorm_le_bound hs
  intro x
  let e := x - line v x
  let A := line u e
  let B := - (⟪v, x⟫ • (v - line u v))
  have he : (line u - line v) x = A + B := by
    change line u x - line v x = line u (x - line v x) +
      -(⟪v, x⟫ • (v - line u v))
    rw [← sub_eq_add_neg, map_sub, smul_sub, ← map_smul,
      ← show line v x = ⟪v, x⟫ • v from rfl]
    abel
  have hAB : ⟪A, B⟫ = 0 := by
    simp only [A, B, line, rankOne_apply, inner_smul_left, inner_neg_right, inner_smul_right]
    have h := line_residual_inner u v hu
    change ⟪u, v - (⟪u, v⟫ • u)⟫ = 0 at h
    simp only [h, mul_zero, neg_zero]
  have hA : ‖A‖ ≤ s * ‖e‖ := by
    change ‖⟪u, e⟫ • u‖ ≤ _
    rw [norm_smul, hu, mul_one]
    have hvE : ⟪v, e⟫ = 0 := line_residual_inner v x hv
    have h : ⟪u - line v u, e⟫ = ⟪u, e⟫ := by
      simp only [inner_sub_left, line, rankOne_apply, inner_smul_left, hvE, mul_zero, sub_zero]
    rw [← h]
    simpa only [line_residual_symmetric u v hu hv] using norm_inner_le_norm (u - line v u) e
  have hB : ‖B‖ = s * ‖line v x‖ := by
    simp only [B, s, line, rankOne_apply, norm_neg, norm_smul, hv, mul_one]
    rw [mul_comm]
  have hAB₂ : ‖A + B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
    simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hAB
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hs (norm_nonneg _))).mp
  rw [he, hAB₂, hB]
  have h₀ := pow_le_pow_left₀ (norm_nonneg _) hA 2
  simp only [mul_pow] at h₀ ⊢
  calc
    _ ≤ s ^ 2 * ‖e‖ ^ 2 + s ^ 2 * ‖line v x‖ ^ 2 := add_le_add h₀ le_rfl
    _ = _ := by rw [← mul_add, add_comm (‖e‖ ^ 2), ← line_pythagoras v x hv]

theorem line_difference_eq_residual (u v : H) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖line u - line v‖ = ‖v - line u v‖ := by
  apply le_antisymm (line_difference_le_residual u v hu hv)
  have h := (line u - line v).le_opNorm v
  rw [hv, mul_one] at h
  have hV : line v v = v := by
    simp [line, rankOne_apply, inner_self_eq_norm_sq_to_K, hv]
  change ‖line u v - line v v‖ ≤ _ at h
  rwa [hV, norm_sub_rev] at h

end Papers.LowTotalDegree.BCSHalting.ALTPhaseFreeLineReplacement
