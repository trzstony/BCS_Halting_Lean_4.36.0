module

public import Papers.LowTotalDegree.BCSHalting.ALTActualClassFrames
import Mathlib.Tactic

/-! Instantiate the physical frame theorem with the quotient by the
actual high-rectangle relation on the surviving nonzero blocks. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTCoordinateClassExtraction

open Matrix Round ALTFiniteExpandingPartition ALTFiniteClassIndex ALTActualKeptClasses
open ALTActualHighEquivalence ALTKeptProjection ALTActualBadBlockDeletion
open ALTActualClassFrames ALTClassFrames ALTMatrixSmoothing
open scoped Matrix.Norms.Frobenius

variable {d k : Type} [Fintype d] [DecidableEq d] [Nonempty d] [Fintype k] [Nonempty k]
variable (U : k → unitary (Matrix d d ℂ)) (gap edit : ℝ) (D : ExpandingPartition U gap edit)
variable (N : ℕ) (ρ : ℝ)
variable (deleted : Finset (Fin D.kept ⊕ Fin D.discarded))
local notation "I" => Fin D.kept ⊕ Fin D.discarded
local notation "K" => (Subtype (Membership.mem (kept D.block deleted)))

def classSetoid (hgap : gap ≤ 1) (hρ : 0 ≤ ρ) (hSmall : ρ ≤ 1 / 65536)
    (hσ : √((1 - gap) ^ N) ≤ ρ ^ 4)
    (hClean : ∀ i j, BadEigenvalue U gap edit D N ρ i j → i ∈ deleted ∨ j ∈ deleted) : Setoid K :=
  ⟨fun i j => High U gap edit D N ρ (i : I) (j : I),
    high_equivalence U gap edit D N ρ deleted hgap hρ hSmall hσ hClean⟩

omit [Nonempty d] [Nonempty k] in
def weight (a : K) : ℕ := (D.block a.val).rank

omit [Nonempty d] [Nonempty k] in
def includeBlock : K ↪ I := ⟨Subtype.val, Subtype.val_injective⟩

omit [Nonempty d] [Nonempty k] in
theorem pos_weight (a : K) : 0 < weight U gap edit D deleted a :=
  Nat.pos_of_ne_zero (ALTAssemblyRankLoss.rank_nonzero_of_proj_ne_zero _
    (D.block_projection a.val) (kept_nonzero U gap edit D deleted a)).ne

set_option maxHeartbeats 900000 in
-- Specialize to the dependent finite slot index of the actual physical partition.
theorem actual_classes (hgap : gap ≤ 1) (hρ : 0 ≤ ρ) (hSmall : ρ ≤ 1 / 65536)
    (hσ : √((1 - gap) ^ N) ≤ ρ ^ 4)
    (hClean : ∀ i j, BadEigenvalue U gap edit D N ρ i j → i ∈ deleted ∨ j ∈ deleted) :
    let R := classSetoid U gap edit D N ρ deleted hgap hρ hSmall hσ hClean
    let _ : Fintype (Class R) := classFintype R
    let _ : DecidableEq (Class R) := Classical.decEq _
    let n := classSize R
    let r := classRank R (weight U gap edit D deleted)
    let loc := physical R (includeBlock U gap edit D deleted)
    ∃ V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ,
      Gram n r V ∧ (∀ c j, D.block (loc ⟨c, j⟩) * V c j = V c j) ∧
      (∀ c j, (1 - 3 * ρ) * ((D.block (loc ⟨c, j⟩)).rank : ℝ) ≤ r c) ∧
      ∀ c i j, let W := units n r V c i j
        ‖(transition D.units ^ N) W - W‖ ≤ 56 * √ρ * √(r c : ℝ) := by
  classical
  let R := classSetoid U gap edit D N ρ deleted hgap hρ hSmall hσ hClean
  let _ : Fintype (Class R) := classFintype R
  let n := classSize R
  let rk := weight U gap edit D deleted
  let e := includeBlock U gap edit D deleted
  let loc := physical R e
  let root (c : Class R) := e (representative R rk c)
  have hRoot (c : Class R) : D.block (root c) ≠ 0 :=
    kept_nonzero U gap edit D deleted (representative R rk c)
  have hLoc (a : ALTClassFrames.Slot n) : D.block (loc a) ≠ 0 :=
    kept_nonzero U gap edit D deleted (place R a)
  have hMin (c : Class R) (j : Fin (n c)) :
      (D.block (root c)).rank ≤ (D.block (loc ⟨c, j⟩)).rank :=
    classRank_le_slot R rk ⟨c, j⟩
  have hRel (c : Class R) (j : Fin (n c)) : High U gap edit D N ρ (loc ⟨c, j⟩) (root c) :=
    R.symm (rel_representative R rk c j)
  exact exists_class_frames U gap edit D n N ρ hgap hρ hSmall hσ root loc loc.injective
    hRoot hLoc hMin hRel

end Papers.LowTotalDegree.BCSHalting.ALTCoordinateClassExtraction
