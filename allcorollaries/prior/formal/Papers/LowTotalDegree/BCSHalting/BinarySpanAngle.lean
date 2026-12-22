module

public import Papers.LowTotalDegree.BCSHalting.BinarySpanTransport
public import Papers.LowTotalDegree.BCSHalting.ElementaryAngleKazhdanBridge
import Mathlib.Tactic

/-! The actual coordinate-independent subgroups attached to binary
spans, and the fixed-space angle for arbitrary pairs of spans of
dimension at most two. Only the complementary EL Kazhdan constant
remains an external input to the angle. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.BinarySpanAngle

open Matrix BinaryAdaptedCoordinates BinarySpanTransport BinaryLinearElementary
open CorrectedCodeMatrixAction ElementaryBlockColumns ElementaryTupleFixedGeometry
open HilbertSubgroupProjection ElementaryCoordinateAngle ElementaryCoordinateProjectionAngle

variable {I A H : Type} [Fintype I] [DecidableEq I] [Ring A] [CharP A 2]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem representable_span (V : Submodule (ZMod 2) (Columns (I := I))) :
    ∃ (D : Set I) (M : (Matrix I I (ZMod 2))ˣ),
      (coordinateSpan D).map (linearOfUnit M).toLinearMap = V := by
  let b := JointCoordinateBasis.jointBasis V ⊥
  refine ⟨leftSet b, adaptedUnit b, ?_⟩
  rw [linearOfUnit_adaptedUnit, image_left]

/-- The actual root-generated stabilizers on coordinate subspaces
extend unambiguously to all binary subspaces. -/
def spanStabilizer (V : Submodule (ZMod 2) (Columns (I := I))) :
    Subgroup (elementary I A) :=
  let h := representable_span V
  (outside h.choose).map (MulAut.conj (binaryGL h.choose_spec.choose)).toMonoidHom

theorem spanStabilizer_eq_of_transport (V : Submodule (ZMod 2) (Columns (I := I)))
    (D : Set I) (M : (Matrix I I (ZMod 2))ˣ)
    (h : (coordinateSpan D).map (linearOfUnit M).toLinearMap = V) :
    spanStabilizer (A := A) V = (outside D).map (MulAut.conj (binaryGL M)).toMonoidHom := by
  unfold spanStabilizer
  exact transported_outside_independent _ _ _ _
    ((representable_span V).choose_spec.choose_spec.trans h.symm)

omit [DecidableEq I] in
theorem commonSet_card {V W : Submodule (ZMod 2) (Columns (I := I))}
    (b : JointCoordinateBasis.JointBasis V W) [Fintype (commonSet b)] :
    Fintype.card (commonSet b) = b.common := by
  let e : commonSet b ≃ Fin b.common :=
    (Equiv.ofInjective (commonIndex b) (commonIndex_injective b)).symm
  exact (@Fintype.card_congr (commonSet b) (Fin b.common) inferInstance inferInstance e).trans
    (Fintype.card_fin _)

omit [DecidableEq I] in
theorem tupleSpan_leftSet {V W : Submodule (ZMod 2) (Columns (I := I))}
    (b : JointCoordinateBasis.JointBasis V W) :
    tupleSpan (commonSet b) (leftTuple b) = leftSet b := rfl

omit [DecidableEq I] in
theorem tupleSpan_rightSet {V W : Submodule (ZMod 2) (Columns (I := I))}
    (b : JointCoordinateBasis.JointBasis V W) :
    tupleSpan (commonSet b) (rightTuple b) = rightSet b := rfl

local notation "CC" => ElementaryTupleFixedGeometry.Complement

/-- The fixed-space angle for arbitrary binary subspaces of dimension
at most two, conditional on the actual complementary root Kazhdan bound
at every reference coordinate span. -/
theorem arbitrary_projection_angle (U : elementary I A →* H ≃ₗᵢ[ℝ] H)
    (V W : Submodule (ZMod 2) (Columns (I := I))) (hr : 10 ^ (12 : ℕ) ≤ Fintype.card I)
    (hV : Module.finrank (ZMod 2) V ≤ 2) (hW : Module.finrank (ZMod 2) W ≤ 2)
    (hKaz : ∀ (D : Set I) [Fintype (CC D)], KazhdanMovement U D (1 / 1000)) :
    ‖(expectation U (spanStabilizer V)).comp
      (expectation U (spanStabilizer W)) - expectation U (spanStabilizer (V ⊓ W))‖ ≤ 1 / 10000 := by
  classical
  let b := JointCoordinateBasis.jointBasis V W
  let D := commonSet b
  let _ := Fintype.ofFinite D
  let _ := Fintype.ofFinite (CC D)
  let M := adaptedUnit b
  let f := leftTuple b
  let g := rightTuple b
  have hCard : Fintype.card D + Fintype.card (CC D) = Fintype.card I := by
    let e : D ⊕ CC D ≃ I := Equiv.Set.sumCompl D
    simpa only [Fintype.card_sum] using
      @Fintype.card_congr (D ⊕ CC D) I inferInstance inferInstance e
  have hCommon : Fintype.card D ≤ 2 := by
    rw [commonSet_card b, b.common_dim]
    exact (Submodule.finrank_mono inf_le_left).trans hV
  have hReal : (Fintype.card D : ℝ) + Fintype.card (CC D) = Fintype.card I := by
    exact_mod_cast hCard
  have hr' : (10 : ℝ) ^ (12 : ℕ) ≤ Fintype.card I := by exact_mod_cast hr
  have hCommon' : (Fintype.card D : ℝ) ≤ 2 := by exact_mod_cast hCommon
  have hSmall : (10 : ℝ) ^ (12 : ℕ) - 2 ≤ Fintype.card (CC D) := by
    linarith only [hReal, hr', hCommon']
  have hAngle := coordinate_projection_angle U D f g (tuples_disjoint b) hSmall
    (by rw [Fintype.card_fin]; exact b.left_dim.trans hV)
    (by rw [Fintype.card_fin]; exact b.right_dim.trans hW) (hKaz D)
  have hV' : spanStabilizer (A := A) V =
      (outside (tupleSpan D f)).map (MulAut.conj (binaryGL M)).toMonoidHom := by
    apply spanStabilizer_eq_of_transport
    rw [show tupleSpan D f = leftSet b from tupleSpan_leftSet b,
      show linearOfUnit M = adaptedEquiv b from linearOfUnit_adaptedUnit b]
    exact image_left b
  have hW' : spanStabilizer (A := A) W =
      (outside (tupleSpan D g)).map (MulAut.conj (binaryGL M)).toMonoidHom := by
    apply spanStabilizer_eq_of_transport
    rw [show tupleSpan D g = rightSet b from tupleSpan_rightSet b,
      show linearOfUnit M = adaptedEquiv b from linearOfUnit_adaptedUnit b]
    exact image_right b
  have hD' : spanStabilizer (A := A) (V ⊓ W) =
      (outside D).map (MulAut.conj (binaryGL M)).toMonoidHom := by
    apply spanStabilizer_eq_of_transport
    rw [show linearOfUnit M = adaptedEquiv b from linearOfUnit_adaptedUnit b]
    exact image_common b
  rw [hV', hW', hD', expectation_angle_conj U]
  exact hAngle

end Papers.LowTotalDegree.BCSHalting.BinarySpanAngle
