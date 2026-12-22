import HaltingLCSLocalWeightedCompleteness
import HaltingLCSLocalWeightedCount
import CeilingRowCopy

/-! The exact rational law drives the manuscript's ceiling copies,
with no denominator-dependent blowup and no extra promise parameter. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

namespace HaltingLCS.LocalWeighted

open HaltingLCS.WeightedRowCopy
open Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition
open HaltingGroupWitness (Word)

variable {I R : Type} [DecidableEq I] [DecidableEq R] [Fintype R]
variable (rels : R → Word I) (W : Word I) (ν : R → ℚ)

def copyWeight (r : GlobalRow rels W) : ExplicitCompiler.Weight :=
  ⟨(rowWeightRat rels W ν r).num.toNat, (rowWeightRat rels W ν r).den⟩

theorem copyWeight_den_pos (r : GlobalRow rels W) :
    0 < (copyWeight rels W ν r).den := Rat.den_pos _

variable (hν : ∀ r, 0 < ν r) (hν₁ : ∑ r, ν r = 1)

include hν in
theorem copyWeight_num_pos (r : GlobalRow rels W) :
    0 < (copyWeight rels W ν r).num := by
  have hn := Rat.num_pos.mpr (rowWeightRat_pos rels W ν hν r)
  change 0 < (rowWeightRat rels W ν r).num.toNat
  omega

include hν in
theorem copyWeight_realValue (r : GlobalRow rels W) :
    Weight.realValue (copyWeight rels W ν r) = (rowWeightRat rels W ν r : ℝ) := by
  have hn := (Rat.num_pos.mpr (rowWeightRat_pos rels W ν hν r)).le
  rw [Weight.realValue, Rat.cast_def]
  change ((rowWeightRat rels W ν r).num.toNat : ℝ) / (rowWeightRat rels W ν r).den =
    ((rowWeightRat rels W ν r).num : ℝ) / (rowWeightRat rels W ν r).den
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hn]

include hν hν₁ in
theorem copyWeight_normalized :
    (∑ r, Weight.realValue (copyWeight rels W ν r)) = 1 := by
  simp only [copyWeight_realValue rels W ν hν]
  exact_mod_cast rowWeightRat_normalized rels W ν hν₁

abbrev uniformRow := Occurrence (multiplicity (copyWeight rels W ν))

theorem uniformRowNonempty (h : ∀ r, 0 < ν r) : Nonempty (uniformRow rels W ν) :=
  occurrences_nonempty _ (copyWeight_den_pos rels W ν) (copyWeight_num_pos rels W ν h)

def uniformLayout : BaseGame.Layout (uniformRow rels W ν) (GlobalVar rels W) :=
  copied (layout rels W) (multiplicity (copyWeight rels W ν))

include hν hν₁ in
theorem uniformRow_count (L : ℕ) (hRel : ∀ r, (rels r).length ≤ L) :
    Fintype.card (uniformRow rels W ν) ≤
      2 * ((Fintype.card R + 2) * gadgetBound L W.length) := by
  have h := (occurrence_card_bounds (copyWeight rels W ν) (copyWeight_den_pos rels W ν)
    (copyWeight_normalized rels W ν hν hν₁)).2
  exact h.trans (Nat.mul_le_mul_left 2 (global_row_count rels W L hRel))

theorem uniform_support_card (r : uniformRow rels W ν) :
    ((uniformLayout rels W ν).support r).card = 3 :=
  support_card rels W r.1

variable {Q : Type} [Group Q] [Finite Q]

theorem quotient_uniform_operator_solution (f : I → Q)
    (hRel : ∀ k, HaltingGroupWitness.value f (rels k) = 1)
    (hW : HaltingGroupWitness.value f W ≠ 1) :
    ∃ n, 0 < n ∧ Nonempty (BaseGame.OperatorSolution (uniformLayout rels W ν) n) := by
  obtain ⟨n, hn, ⟨A⟩⟩ := quotient_operator_solution rels W f hRel hW
  exact ⟨n, hn, ⟨operatorSolution (n := multiplicity (copyWeight rels W ν)) A⟩⟩

variable [Fintype I]

noncomputable abbrev uniformGame :=
  letI := uniformRowNonempty rels W ν hν
  BaseGame.game (uniformLayout rels W ν)

theorem quotient_uniform_perfect (f : I → Q)
    (hRel : ∀ k, HaltingGroupWitness.value f (rels k) = 1)
    (hW : HaltingGroupWitness.value f W ≠ 1) :
    ∃ T : Strategy (uniformGame rels W ν hν), T.winProbability = 1 := by
  letI := uniformRowNonempty rels W ν hν
  obtain ⟨n, hn, ⟨A⟩⟩ := quotient_uniform_operator_solution rels W ν f hRel hW
  exact A.exists_perfect hn

theorem uniform_value_gap {g : ℝ}
    (hgap : entangledValue (game rels W ν hν hν₁) ≤ 1 - g) :
    entangledValue (uniformGame rels W ν hν) ≤ 1 - g / 2 := by
  apply ceiling_value_gap (layout rels W) (copyWeight rels W ν)
    (copyWeight_den_pos rels W ν) (copyWeight_num_pos rels W ν hν)
    (copyWeight_normalized rels W ν hν hν₁)
  have he : (Weight.realValue ∘ copyWeight rels W ν) =
      fun r => (rowWeightRat rels W ν r : ℝ) :=
    funext (copyWeight_realValue rels W ν hν)
  simp only [he]
  exact hgap

end HaltingLCS.LocalWeighted
