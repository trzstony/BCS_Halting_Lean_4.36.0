module

public import Papers.LowTotalDegree.BCSHalting.ALTCoordinateClassExtraction
public import Papers.LowTotalDegree.BCSHalting.ALTRankNormalizedComparison
import Mathlib.Tactic

/-! Summing in class slots counts each surviving physical block exactly once. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTCoordinateRetainedMass

open Matrix Round ALTFiniteClassIndex ALTKeptProjection ALTFiniteExpandingPartition
open scoped Matrix.Norms.Frobenius

variable {d k : Type} [Fintype d] [DecidableEq d] [Fintype k] [Nonempty k]
variable (U : k → unitary (Matrix d d ℂ)) (gap edit : ℝ) (D : ExpandingPartition U gap edit)
variable (deleted : Finset (Fin D.kept ⊕ Fin D.discarded))
local notation "K" => (Subtype (Membership.mem (kept D.block deleted)))
local notation "I" => Fin D.kept ⊕ Fin D.discarded

omit [Nonempty k] in
theorem physical_sum (R : Setoid K) :
    let _ : Fintype (Class R) := classFintype R
    (∑ a : Slot R, D.block ((physical R ⟨Subtype.val, Subtype.val_injective⟩) a)) =
      ∑ i ∈ kept D.block deleted, D.block i := by
  classical
  let _ : Fintype (Class R) := classFintype R
  have h : (∑ a : Slot R, D.block ((slotsEquiv R a).val)) = ∑ i : K, D.block i.val :=
    Equiv.sum_comp (slotsEquiv R) (fun i : K => D.block i.val)
  change (∑ a : Slot R, D.block ((slotsEquiv R a).val)) = _
  rw [h]
  exact Finset.sum_attach (kept D.block deleted) D.block

omit [Nonempty k] in
theorem physical_trace_loss (R : Setoid K) :
    let _ : Fintype (Class R) := classFintype R
    (1 - ∑ a : Slot R, D.block ((physical R ⟨Subtype.val, Subtype.val_injective⟩) a)).trace.re =
      ∑ j ∈ deleted, ((D.block j).rank : ℝ) := by
  classical
  let _ : Fintype (Class R) := classFintype R
  dsimp only
  rw [physical_sum U gap edit D deleted R]
  exact retained_trace_loss D.block deleted D.block_projection D.block_sum

end Papers.LowTotalDegree.BCSHalting.ALTCoordinateRetainedMass
