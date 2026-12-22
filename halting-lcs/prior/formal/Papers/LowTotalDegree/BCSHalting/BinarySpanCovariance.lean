module

public import Papers.LowTotalDegree.BCSHalting.BinarySpanStabilizers
import Mathlib.Tactic

/-! The actual elementary span subgroup is covariant under every
binary change of coordinates, not just coordinate permutations. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.BinarySpanCovariance

open Matrix BinaryAdaptedCoordinates BinarySpanTransport BinaryLinearElementary
open CorrectedCodeMatrixAction ElementaryBlockColumns BinarySpanAngle

variable {I A : Type} [Fintype I] [DecidableEq I] [Ring A] [CharP A 2]

theorem spanStabilizer_covariance (V : Submodule (ZMod 2) (Columns (I := I)))
    (M : (Matrix I I (ZMod 2))ˣ) :
    spanStabilizer (A := A) (V.map (linearOfUnit M).toLinearMap) =
      (spanStabilizer V).map (MulAut.conj (binaryGL M)).toMonoidHom := by
  obtain ⟨D, N, hV⟩ := representable_span V
  have hMap : (coordinateSpan D).map (linearOfUnit (M * N)).toLinearMap =
      V.map (linearOfUnit M).toLinearMap := by
    rw [← hV, ← Submodule.map_comp]
    congr 1
    apply LinearMap.ext
    exact linearOfUnit_mul M N
  rw [spanStabilizer_eq_of_transport (A := A) _ D (M * N) hMap,
    spanStabilizer_eq_of_transport (A := A) V D N hV, map_mul, Subgroup.map_map]
  congr 1
  apply MonoidHom.ext
  intro x
  change (binaryGL (A := A) M * binaryGL N) * x * (binaryGL M * binaryGL N)⁻¹ =
    binaryGL M * (binaryGL N * x * (binaryGL N)⁻¹) * (binaryGL M)⁻¹
  group

theorem line_map (M : (Matrix I I (ZMod 2))ˣ) (a : Columns (I := I)) :
    (ZMod 2 ∙ a).map (linearOfUnit M).toLinearMap = ZMod 2 ∙ linearOfUnit M a := by
  rw [Submodule.map_span, Set.image_singleton]
  rfl

theorem line_stabilizer_covariance (M : (Matrix I I (ZMod 2))ˣ) (a : Columns (I := I)) :
    spanStabilizer (A := A) (ZMod 2 ∙ linearOfUnit M a) =
      (spanStabilizer (ZMod 2 ∙ a)).map (MulAut.conj (binaryGL M)).toMonoidHom := by
  rw [← line_map M a]
  exact spanStabilizer_covariance (ZMod 2 ∙ a) M

end Papers.LowTotalDegree.BCSHalting.BinarySpanCovariance
