module

public import Papers.LowTotalDegree.BCSHalting.ComparisonAdjustableGap
import Mathlib.Tactic

/-! The decimal in the manuscript is a numerical description of an exact threshold. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.ComparisonAdjustableGap

/-- Strict rational bounds bracketing the exact positive-root threshold. -/
theorem threshold_decimal :
    (91330518318 / 100000000000 : ℝ) < threshold ∧
      threshold < (91330518319 / 100000000000 : ℝ) := by
  let a : ℝ := 2 * (91330518318 / 100000000000) - 1
  let b : ℝ := 2 * (91330518319 / 100000000000) - 1
  have ha : poly a < 0 := by norm_num [poly, a]
  have hb : 0 < poly b := by norm_num [poly, b]
  have h₁ : a < root := by
    by_contra! h
    rcases lt_or_eq_of_le h with h | h
    · linarith [poly_strict_of_pos root_pos.le h, poly_root]
    · rw [← h, poly_root] at ha
      exact (lt_irrefl _ ha)
  have h₂ : root < b := by
    by_contra! h
    rcases lt_or_eq_of_le h with h | h
    · have hp : 0 ≤ b := by norm_num [b]
      linarith [poly_strict_of_pos hp h, poly_root]
    · rw [h, poly_root] at hb
      exact (lt_irrefl _ hb)
  unfold threshold
  constructor <;> dsimp only [a, b] at h₁ h₂ <;> linarith

end Papers.LowTotalDegree.BCSHalting.ComparisonAdjustableGap
