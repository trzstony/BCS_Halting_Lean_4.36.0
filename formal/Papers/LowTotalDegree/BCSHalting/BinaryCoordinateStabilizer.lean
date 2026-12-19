module

public import Papers.LowTotalDegree.BCSHalting.BinaryBLRRows
public import Papers.LowTotalDegree.BCSHalting.BinarySpanAngle
import Mathlib.Tactic

/-! Exact identification of the binary line stabilizer with the elementary
root-generated coordinate subgroup used by the finite precision compiler. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.BinaryCoordinateStabilizer

open Matrix BinaryAdaptedCoordinates BinaryBLRRows BinarySpanAngle
open BinarySpanTransport BinaryLinearElementary ElementaryBlockColumns CorrectedCodeMatrixAction

variable {I R : Type} [Fintype I] [DecidableEq I] [Ring R] [CharP R 2]

omit [Fintype I] in
theorem line_coordinate (i : I) :
    line (Pi.single i (1 : ZMod 2)) = coordinateSpan ({i} : Set I) := by
  apply le_antisymm
  · intro x hx
    rcases mem_line.mp hx with rfl | rfl
    · exact (coordinateSpan ({i} : Set I)).zero_mem
    · intro j hj
      have he : j ≠ i := fun h => hj (Set.mem_singleton_iff.mpr h)
      simp only [Pi.single_eq_of_ne he]
  · intro x hx
    apply Submodule.mem_span_singleton.mpr
    refine ⟨x i, ?_⟩
    funext j
    change x i * (Pi.single i (1 : ZMod 2) : Columns (I := I)) j = x j
    by_cases hj : j = i
    · subst j
      rw [Pi.single_eq_same, mul_one]
    · rw [Pi.single_eq_of_ne hj, mul_zero]
      exact (hx j (fun h => hj (Set.mem_singleton_iff.mp h))).symm

theorem line_fixColumn (i : I) :
    spanStabilizer (A := R) (line (Pi.single i (1 : ZMod 2))) = fixColumn i := by
  rw [line_coordinate]
  have he : (coordinateSpan ({i} : Set I)).map
      (linearOfUnit (1 : (Matrix I I (ZMod 2))ˣ)).toLinearMap = coordinateSpan {i} := by
    have he' : (linearOfUnit (1 : (Matrix I I (ZMod 2))ˣ)).toLinearMap = LinearMap.id := by
      apply LinearMap.ext
      exact linearOfUnit_one
    rw [he', Submodule.map_id]
  rw [spanStabilizer_eq_of_transport _ {i} 1 he, map_one]
  have hConj : (MulAut.conj (1 : elementary I R)).toMonoidHom = MonoidHom.id _ := by
    apply MonoidHom.ext
    intro x
    simp
  rw [hConj, Subgroup.map_id]
  unfold outside fixColumn
  congr 1
  ext g
  constructor
  · rintro ⟨j, k, hjk, hk, b, rfl⟩
    exact ⟨j, k, hjk, fun e => hk (Set.mem_singleton_iff.mpr e.symm), b, rfl⟩
  · rintro ⟨j, k, hjk, hk, b, rfl⟩
    exact ⟨j, k, hjk, fun e => hk (Set.mem_singleton_iff.mp e).symm, b, rfl⟩

end Papers.LowTotalDegree.BCSHalting.BinaryCoordinateStabilizer
