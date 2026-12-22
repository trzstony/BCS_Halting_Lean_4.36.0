module

public import Papers.LowTotalDegree.ProjectionPCPErrorBudget
public import Papers.LowTotalDegree.BCSHalting.SharpBlock
import Mathlib.Tactic

/-! Exact composition of the two quantitative transfers in the
projection-game corollary. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPShortGap

open BCSHalting

def gap (γ₀ : ℝ) : ℝ :=
  γ₀ / (5 * 10 ^ (8 : ℕ) * sharpBlockConstant 100 ^ 2 * max 1 (sharpBlockConstant 3))

theorem gap_pos {γ₀ : ℝ} (h : 0 < γ₀) : 0 < gap γ₀ := by
  unfold gap sharpBlockConstant
  positivity

theorem composed_gap {γ₀ γ e ζ : ℝ} (hγ : γ₀ ≤ γ)
    (hField : γ ≤ 5000 * sharpBlockConstant 100 ^ 2 * e)
    (hShort : e ≤ 10 ^ (5 : ℕ) * max 1 (sharpBlockConstant 3) * ζ) :
    gap γ₀ ≤ ζ := by
  have hK : 0 < sharpBlockConstant 100 := by unfold sharpBlockConstant; positivity
  have hB : 0 < max 1 (sharpBlockConstant 3) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hDen : 0 < (5 * 10 ^ (8 : ℕ) * sharpBlockConstant 100 ^ 2 *
      max 1 (sharpBlockConstant 3) : ℝ) := by positivity
  rw [gap, div_le_iff₀ hDen]
  have h := (hγ.trans hField).trans (mul_le_mul_of_nonneg_left hShort (by positivity))
  convert h using 1; ring

end Papers.LowTotalDegree.ProjectionPCPShortGap
