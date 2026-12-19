module

public import Papers.LowTotalDegree.BCSHalting.TracialBinaryRows
public import Papers.LowTotalDegree.BCSHalting.TracialSpanAngle
public import Papers.LowTotalDegree.BCSHalting.EJDiagonalKazhdan
import Mathlib.Tactic

/-! The angle proof only uses the complementary block to the common
reference span of dimension at most two. Its Kazhdan hypothesis is
therefore restricted to those reference sets; it is not requested on
empty or one-element complementary blocks. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.SmallComplementSpanAngle

open Filter Matrix BinaryAdaptedCoordinates BinarySpanTransport BinaryLinearElementary
open CorrectedCodeMatrixAction ElementaryBlockColumns ElementaryTupleFixedGeometry
open HilbertSubgroupProjection ElementaryCoordinateAngle ElementaryCoordinateProjectionAngle
open BinarySpanAngle ComplexSpanAngle TracialSpanAngle TracialCompletionAction TracialBinaryRows
open TracialUnitaryQuotient (GroupQuotient)

local notation "CC" => ElementaryTupleFixedGeometry.Complement

section RealAngle

variable {I A H : Type} [Fintype I] [DecidableEq I] [Ring A] [CharP A 2]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem projection_angle_small_reference (U : elementary I A →* H ≃ₗᵢ[ℝ] H)
    (V W : Submodule (ZMod 2) (Columns (I := I))) (hr : 10 ^ (12 : ℕ) ≤ Fintype.card I)
    (hV : Module.finrank (ZMod 2) V ≤ 2) (hW : Module.finrank (ZMod 2) W ≤ 2)
    (hKaz : ∀ (D : Set I) [Fintype D] [Fintype (CC D)],
      Fintype.card D ≤ 2 → KazhdanMovement U D (1 / 1000)) :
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
    (by rw [Fintype.card_fin]; exact b.right_dim.trans hW) (hKaz D hCommon)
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

end RealAngle

section ComplexAngle

variable {I A H : Type} [Fintype I] [DecidableEq I] [Ring A] [CharP A 2]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local instance realInner : InnerProductSpace ℝ H := InnerProductSpace.complexToReal

theorem complex_projection_angle_small_reference
    (U : elementary I A →* H ≃ₗᵢ[ℂ] H)
    (V W : Submodule (ZMod 2) (BinaryAdaptedCoordinates.Columns (I := I)))
    (hr : 10 ^ (12 : ℕ) ≤ Fintype.card I)
    (hV : Module.finrank (ZMod 2) V ≤ 2) (hW : Module.finrank (ZMod 2) W ≤ 2)
    (hKaz : ∀ (D : Set I) [Fintype D] [Fintype (CC D)],
      Fintype.card D ≤ 2 → ∀ x ∈ (fixed U (diagonal D))ᗮ, ∃ g : DiagRoot (A := A) D,
        (1 / 1000 : ℝ) / Real.sqrt (Fintype.card (ElementaryTupleFixedGeometry.Complement D)) *
          ‖x‖ ≤
          ‖U (g.operator D) x - x‖) :
    ‖(expectation U (spanStabilizer V)).comp
      (expectation U (spanStabilizer W)) - expectation U (spanStabilizer (V ⊓ W))‖ ≤ 1 / 10000 := by
  have hR (D : Set I) [Fintype D] [Fintype (CC D)] (hD : Fintype.card D ≤ 2) :
      KazhdanMovement (realAction U) D (1 / 1000) := by
    intro x hx
    exact hKaz D hD x ((orthogonal_real_eq_complex U _ x).1 hx)
  have hReal := projection_angle_small_reference (realAction U) V W hr hV hW hR
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  let T := (expectation (realAction U) (spanStabilizer V)).comp
    (expectation (realAction U) (spanStabilizer W)) -
      expectation (realAction U) (spanStabilizer (V ⊓ W))
  have hx := T.le_opNorm x
  change ‖expectation (realAction U) (spanStabilizer V)
      (expectation (realAction U) (spanStabilizer W) x) -
      expectation (realAction U) (spanStabilizer (V ⊓ W)) x‖ ≤ _ at hx
  rw [expectation_real_eq_complex, expectation_real_eq_complex, expectation_real_eq_complex] at hx
  exact hx.trans (mul_le_mul_of_nonneg_right hReal (norm_nonneg x))

end ComplexAngle

section TracialAngle

variable {I A : Type} [Fintype I] [DecidableEq I] [Ring A] [CharP A 2]
variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable (φ : elementary I A →* GroupQuotient Ω dim)

theorem tracial_projection_angle_small_reference
    (V W : Submodule (ZMod 2) (BinaryAdaptedCoordinates.Columns (I := I)))
    (hr : 10 ^ (12 : ℕ) ≤ Fintype.card I)
    (hV : Module.finrank (ZMod 2) V ≤ 2) (hW : Module.finrank (ZMod 2) W ≤ 2)
    (hKaz : ∀ (D : Set I) [Fintype D] [Fintype (CC D)],
      Fintype.card D ≤ 2 → ∀ x ∈ (fixed (exactIso dim Ω φ) (diagonal D))ᗮ,
        ∃ g : DiagRoot (A := A) D,
        (1 / 1000 : ℝ) / Real.sqrt (Fintype.card (ElementaryTupleFixedGeometry.Complement D)) *
          ‖x‖ ≤ ‖TracialCompletionAction.action dim Ω φ (g.operator D) x - x‖) :
    ‖(expectation (exactIso dim Ω φ) (spanStabilizer V)).comp
      (expectation (exactIso dim Ω φ) (spanStabilizer W)) -
        expectation (exactIso dim Ω φ) (spanStabilizer (V ⊓ W))‖ ≤ 1 / 10000 :=
  complex_projection_angle_small_reference (exactIso dim Ω φ) V W hr hV hW hKaz

theorem tracial_angle_small_reference
    (hr : 10 ^ (12 : ℕ) ≤ Fintype.card I)
    (hKaz : ∀ (D : Set I) [Fintype D] [Fintype (CC D)], Fintype.card D ≤ 2 →
      ∀ x ∈ (fixed (exactIso dim Ω φ) (diagonal D))ᗮ, ∃ g : DiagRoot (A := A) D,
        (1 / 1000 : ℝ) / Real.sqrt (Fintype.card (CC D)) * ‖x‖ ≤
          ‖TracialCompletionAction.action dim Ω φ (g.operator D) x - x‖) :
    Angle dim Ω φ := by
  intro V W hV hW
  exact tracial_projection_angle_small_reference dim Ω φ V W hr hV hW hKaz

end TracialAngle

section FreeRing

variable {I : Type} [Fintype I] [DecidableEq I]
variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable (φ : elementary I MatrixMachineWitness.A →* GroupQuotient Ω dim)

set_option maxHeartbeats 1800000 in
-- The exact complementary Kazhdan theorem always applies to these
-- reference sets: a block of codimension at most two has rank at least three.
theorem free_tracial_angle (hr : 10 ^ (12 : ℕ) ≤ Fintype.card I) :
    Angle dim Ω φ := by
  apply tracial_angle_small_reference dim Ω φ hr
  intro D _ _ hD x hx
  classical
  have hCard : Fintype.card D + Fintype.card (CC D) = Fintype.card I := by
    let e : D ⊕ CC D ≃ I := Equiv.Set.sumCompl D
    simpa only [Fintype.card_sum] using
      @Fintype.card_congr (D ⊕ CC D) I inferInstance inferInstance e
  have hBig : 5 ≤ Fintype.card I := (by norm_num : 5 ≤ 10 ^ (12 : ℕ)).trans hr
  have hComp : 3 ≤ Fintype.card (CC D) := by omega
  let _ : InnerProductSpace ℝ (L2 dim Ω) := InnerProductSpace.complexToReal
  let U := realAction (exactIso dim Ω φ)
  exact EJDiagonalKazhdan.complementary_movement D hComp U x
    ((orthogonal_real_eq_complex (exactIso dim Ω φ) (diagonal D) x).2 hx)

end FreeRing

end Papers.LowTotalDegree.BCSHalting.SmallComplementSpanAngle
