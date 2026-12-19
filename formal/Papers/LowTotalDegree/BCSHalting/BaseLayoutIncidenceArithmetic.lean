module

public import Papers.LowTotalDegree.BCSHalting.BaseLayoutWidthArithmetic
public import Papers.LowTotalDegree.BCSHalting.BaseGameGapOrdered
import Mathlib.Tactic

/-! The actual compiled incidence minimum is the mass of a ternary row:
all rows are uniform at the row stage, and none has more than three slots. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.BaseLayoutIncidenceArithmetic

open HaltingLinearCompiler BaseSlofstraCompiler BaseLayoutWidthArithmetic BaseGameGapOrdered

variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
    (r : K → List I) [DecidableEq (ConjIdx r)] (j : I)

set_option maxSynthPendingDepth 30 in
theorem incidenceMin_eq [Nonempty (rows r)] :
    incidenceMin (layout r j) = ((3 : ℚ) * Fintype.card (rows r))⁻¹ := by
  let D := layout r j
  let x : rows r := .inl (.inl (.inl (j, j)))
  let Q := (supportedPairs D).image (fun p => BaseGame.mass D p.1 p.2)
  have hx : (D.support x).card = 3 := by
    rw [width_eq]
    rfl
  have hP : 0 < (Fintype.card (rows r) : ℚ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (rows r))
  apply le_antisymm
  · obtain ⟨v, hv⟩ := D.nonempty x
    have hmem : BaseGame.mass D x v ∈ Q := by
      apply Finset.mem_image.mpr
      exact ⟨(x, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
    have hle := Finset.min'_le Q _ hmem
    change incidenceMin D ≤ BaseGame.mass D x v at hle
    rwa [BaseGame.mass, ite_eq_left hv, hx, mul_comm] at hle
  · apply Finset.le_min'
    intro y hy
    obtain ⟨⟨q, v⟩, hq, rfl⟩ := Finset.mem_image.mp hy
    have hv := (Finset.mem_filter.mp hq).2
    rw [BaseGame.mass, ite_eq_left hv]
    have hcard : ((D.support q).card : ℚ) ≤ 3 := by
      exact_mod_cast width_le_three r j q
    have hz : 0 < (((D.support q).card : ℕ) : ℚ) := by
      exact_mod_cast (Finset.card_pos.mpr (D.nonempty q) : 0 < (D.support q).card)
    apply inv_anti₀ (mul_pos hP hz)
    rw [mul_comm (3 : ℚ)]
    exact mul_le_mul_of_nonneg_left hcard hP.le

end Papers.LowTotalDegree.BCSHalting.BaseLayoutIncidenceArithmetic
