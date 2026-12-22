module

public import Papers.LowTotalDegree.BCSHalting.ComplexSpanAngle
public import Papers.LowTotalDegree.BCSHalting.TracialHilbertAction
import Mathlib.Tactic

/-! Application of the arbitrary binary span angle to the actual
completed Hilbert action from the tracial matrix quotient. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialSpanAngle

open Filter TracialUnitaryQuotient TracialCompletionAction
open CorrectedCodeMatrixAction ElementaryBlockColumns ElementaryTupleFixedGeometry
open HilbertSubgroupProjection ElementaryCoordinateAngle BinarySpanAngle ComplexSpanAngle

variable {J I A : Type} [Fintype I] [DecidableEq I] [Ring A] [CharP A 2]
variable (dim : J → ℕ) (Ω : Ultrafilter J)
variable (φ : elementary I A →* GroupQuotient Ω dim)

def exactIso : elementary I A →* (L2 dim Ω ≃ₗᵢ[ℂ] L2 dim Ω) :=
  ofGroupIsometries (TracialCompletionAction.action dim Ω φ)

omit [CharP A 2] in
theorem exactIso_apply (g : elementary I A) (x : L2 dim Ω) :
    exactIso dim Ω φ g x = TracialCompletionAction.action dim Ω φ g x := rfl

/-- The actual tracial L² angle needed by the sign-correction argument.
The only movement premise is on the genuine complementary elementary
block action. -/
theorem tracial_arbitrary_projection_angle
    (V W : Submodule (ZMod 2) (BinaryAdaptedCoordinates.Columns (I := I)))
    (hr : 10 ^ (12 : ℕ) ≤ Fintype.card I)
    (hV : Module.finrank (ZMod 2) V ≤ 2) (hW : Module.finrank (ZMod 2) W ≤ 2)
    (hKaz : ∀ (D : Set I) [Fintype (ElementaryTupleFixedGeometry.Complement D)],
      ∀ x ∈ (fixed (exactIso dim Ω φ) (diagonal D))ᗮ, ∃ g : DiagRoot (A := A) D,
        (1 / 1000 : ℝ) / Real.sqrt (Fintype.card (ElementaryTupleFixedGeometry.Complement D)) *
          ‖x‖ ≤ ‖TracialCompletionAction.action dim Ω φ (g.operator D) x - x‖) :
    ‖(expectation (exactIso dim Ω φ) (spanStabilizer V)).comp
      (expectation (exactIso dim Ω φ) (spanStabilizer W)) -
        expectation (exactIso dim Ω φ) (spanStabilizer (V ⊓ W))‖ ≤ 1 / 10000 :=
  arbitrary_complex_projection_angle (exactIso dim Ω φ) V W hr hV hW hKaz

end Papers.LowTotalDegree.BCSHalting.TracialSpanAngle
