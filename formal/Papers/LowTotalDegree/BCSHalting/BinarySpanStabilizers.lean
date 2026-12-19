module

public import Papers.LowTotalDegree.BCSHalting.BinarySpanAngle
import Mathlib.Tactic

/-! Further exact identities for the actual binary-span subgroups:
inclusion reverses and the zero span has the full elementary group. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.BinarySpanStabilizers

open Matrix BinaryAdaptedCoordinates BinarySpanTransport BinaryLinearElementary BinarySpanAngle
open CorrectedCodeMatrixAction ElementaryBlockColumns

variable {I A : Type} [Fintype I] [DecidableEq I] [Ring A]

theorem outside_empty : (outside (∅ : Set I) : Subgroup (elementary I A)) = ⊤ := by
  apply Subgroup.map_injective (f := (elementary I A).subtype) Subtype.val_injective
  rw [Subgroup.map_top, Subgroup.range_subtype, outside, MonoidHom.map_closure]
  unfold elementary
  congr 1
  ext x
  constructor
  · rintro ⟨g, ⟨i, j, hij, _, a, rfl⟩, rfl⟩
    exact ⟨i, j, hij, a, rfl⟩
  · rintro ⟨i, j, hij, a, rfl⟩
    exact ⟨root i j hij a, ⟨i, j, hij, Set.notMem_empty j, a, rfl⟩, rfl⟩

omit [Fintype I] [DecidableEq I] in
theorem coordinate_empty : coordinateSpan (∅ : Set I) = ⊥ := by
  ext v
  constructor
  · intro hv
    rw [Submodule.mem_bot]
    funext i
    exact hv i (Set.notMem_empty i)
  · intro hv
    rw [Submodule.mem_bot] at hv
    rw [hv]
    exact Submodule.zero_mem _

variable [CharP A 2]

theorem spanStabilizer_bot : spanStabilizer (I := I) (A := A) ⊥ = ⊤ := by
  rw [spanStabilizer_eq_of_transport (A := A) ⊥ ∅ 1 (by rw [coordinate_empty]; simp)]
  rw [outside_empty]
  exact Subgroup.map_top_of_surjective _ (MulAut.conj _).surjective

/-- Span inclusion reverses stabilizer inclusion. The proof uses one
actual joint reference basis, avoiding any arbitrary choices of coordinates. -/
theorem spanStabilizer_anti {V W : Submodule (ZMod 2) (Columns (I := I))} (h : V ≤ W) :
    spanStabilizer (A := A) W ≤ spanStabilizer V := by
  let b := JointCoordinateBasis.jointBasis V W
  let M := adaptedUnit b
  have hV : spanStabilizer (A := A) V =
      (outside (commonSet b)).map (MulAut.conj (binaryGL M)).toMonoidHom := by
    apply spanStabilizer_eq_of_transport
    rw [show linearOfUnit M = adaptedEquiv b from linearOfUnit_adaptedUnit b,
      image_common b, inf_eq_left.mpr h]
  have hW : spanStabilizer (A := A) W =
      (outside (rightSet b)).map (MulAut.conj (binaryGL M)).toMonoidHom := by
    apply spanStabilizer_eq_of_transport
    rw [show linearOfUnit M = adaptedEquiv b from linearOfUnit_adaptedUnit b]
    exact image_right b
  rw [hV, hW]
  exact Subgroup.map_mono (outside_anti (fun _ hx => Or.inl hx))

end Papers.LowTotalDegree.BCSHalting.BinarySpanStabilizers
