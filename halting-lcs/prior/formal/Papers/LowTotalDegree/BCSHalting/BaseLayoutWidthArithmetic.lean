module

public import Papers.LowTotalDegree.BCSHalting.BaseRowOrder
public import Papers.LowTotalDegree.BCSHalting.BaseStrategyApproximationOrdered
import Mathlib.Tactic

/-! Exact small base-row widths before repetition. The single original
marked parity is binary; all other rows from both gadget layers are ternary. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.BaseLayoutWidthArithmetic

open BaseSlofstraCompiler HaltingLinearCompiler BaseRowOrder
open BaseStrategyApproximationOrdered

variable {I K : Type} [DecidableEq I] [DecidableEq K] (r : K → List I)
variable [DecidableEq (ConjIdx r)] (j : I)

abbrev rows := FinalRow (Row I) (Var I K r) (ConjIdx r)
abbrev layout := compile (rowLayout r j) (conjugacy r j)
abbrev order := compiledOrder (linearOrder r j) (conjugacy r j)

def markRow : rows r := .inl (.inl (.inr ()))

theorem width_eq (x : rows r) :
    ((layout r j).support x).card = if x = markRow r then 2 else 3 := by
  rw [← (order r j).length]
  rcases x with ((⟨i, l⟩ | u) | (i | i | c)) | ⟨c, k⟩
  · rfl
  · cases u
    rfl
  · rfl
  · rfl
  · rfl
  · rfl

theorem width_le_three (x : rows r) : ((layout r j).support x).card ≤ 3 := by
  rw [width_eq]
  split <;> decide

theorem maxLen_eq_four [Fintype (rows r)] : maxLen (layout r j) = 4 := by
  rw [maxLen, max_eq_left]
  apply Finset.sup_le
  intro x _
  exact (width_le_three r j x).trans (by decide)

end Papers.LowTotalDegree.BCSHalting.BaseLayoutWidthArithmetic
