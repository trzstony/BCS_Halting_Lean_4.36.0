module

public import Papers.LowTotalDegree.BCSHalting.ALTPhaseFreeLineReplacement
import Mathlib.Tactic

/-! The exact line projection norm in terms of overlap, suitable for
the diagonal comparison between a block identity and its retained
common-rank subprojection. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTLineOverlapFormula

open InnerProductSpace ALTPhaseFreeLineReplacement
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
local notation "⟪" x ", " y "⟫" => inner ℂ x y

theorem line_difference_sq (u v : H) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖line u - line v‖ ^ 2 = 1 - ‖⟪u, v⟫‖ ^ 2 := by
  rw [line_difference_eq_residual u v hu hv]
  have h := line_pythagoras u v hu
  simp only [hv, one_pow, line, rankOne_apply, norm_smul, hu, mul_one] at h
  change (1 : ℝ) = ‖⟪u, v⟫‖ ^ 2 + ‖v - line u v‖ ^ 2 at h
  linarith only [h]

theorem line_difference_overlap (u v : H) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖line u - line v‖ = √(1 - ‖⟪u, v⟫‖ ^ 2) := by
  rw [← line_difference_sq u v hu hv, Real.sqrt_sq (norm_nonneg _)]

theorem line_difference_le_sqrt (u v : H) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (ε : ℝ) (hOverlap : 1 - ε ≤ ‖⟪u, v⟫‖ ^ 2) :
    ‖line u - line v‖ ≤ √ε := by
  rw [line_difference_overlap u v hu hv]
  exact Real.sqrt_le_sqrt (by linarith only [hOverlap])

end Papers.LowTotalDegree.BCSHalting.ALTLineOverlapFormula
