module
public import Papers.LowTotalDegree.BCSHalting.FilteredComponentChoice
public import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic

/-! Exact squared survival threshold when replacing the marked word
by its nearby center sign. -/
@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.MarkedSignSurvival

theorem squared_separation {H : Type} [NormedAddCommGroup H] (u sign one : H)
    (hu : 1 / 2 ≤ ‖u - one‖) :
    1 / 4 - ‖u - sign‖ ≤ ‖sign - one‖ ^ 2 := by
  have ht := (norm_sub_le_norm_sub_add_norm_sub u sign one)
  have hl : 1 / 2 ≤ ‖u - sign‖ + ‖sign - one‖ := hu.trans ht
  have hn := sq_nonneg (‖sign - one‖ - 1 / 2)
  nlinarith only [hl, hn]

end Papers.LowTotalDegree.BCSHalting.MarkedSignSurvival
