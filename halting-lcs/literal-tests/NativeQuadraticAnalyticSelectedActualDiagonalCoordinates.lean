import NativeQuadraticAnalyticSelectedSpec
import ActualDiagonalGroup
import Papers.LowTotalDegree.BCSHalting.HaltingLCSExtendCornerGerm

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3500
set_option quotPrecheck false

namespace HaltingLCS.QuadraticSelected
open HaltingLCS.ActualCornerErrors
open HaltingLCS.LiteralTests
open Filter Papers.LowTotalDegree.BCSHalting
open HaltingLCS.LiteralTests
open HaltingLCSExtendSplits HaltingLCSExtendInput HaltingLCSExtendGerm
open HaltingLCSExtendCornerGerm HaltingLCSExtendWords.Base
open HaltingLCS.SteinbergExtension HaltingLCSExtendTable HaltingLCSRootWords HaltingLCSExtendTraceGerm

noncomputable section
variable (Ω : Ultrafilter ℕ) (T : ℕ → Spec) (r : ℕ) (hr : 4 < r) (dim : ℕ → ℕ)
variable (R : CornerRoots (Ω : Filter ℕ) dim (fun n => V1 (T n)) (fun n => V2 (T n))
  (manuscriptGeometry r hr))
variable {S : Type}
variable (coords : Coordinates S ≃ₗ[ZMod 2] CoeffGerm (Ω : Filter ℕ) (fun n => V1 (T n)))
variable (hunit : coords (basisDigit none) = cls (Ω : Filter ℕ) (fun n => V1 (T n)) R.unit)

-- Choose the coordinates once for the common first-degree germ.
theorem selected_exists_coordinates (hU : ∀ i, R.unit i = firstUnit (T i)) :
    ∃ (S : Type) (e : Coordinates S ≃ₗ[ZMod 2] CoeffGerm (Ω : Filter ℕ) (fun n => V1 (T n))),
      e (basisDigit none) = cls (Ω : Filter ℕ) (fun n => V1 (T n)) R.unit :=
  exists_coordinates _ (unit_survives (Ω : Filter ℕ) (fun n => V1 (T n)) R.unit
    (Eventually.of_forall fun i => by rw [hU]; exact firstUnit_ne_zero (T i)))

/-- The elementary binary matrix agrees with the polynomial extension at the
unit coefficient inside the concrete first-root subgroup. -/
theorem diagonal_unit_section (i j : Fin r) (hij : i ≠ j) :
    (diagonalRoot r hr (R.extensionInput coords hunit) i j hij (1 : BinaryAlgebra S)).val =
      (R.root (.inl i) (.inl j)
        (cls (Ω : Filter ℕ) (fun n => V2 (T n)) (fun n => R.includeD n (R.unit n)))).toMul := by
  change (((R.extensionInput coords hunit).toBase.poly (topAllowed hij) (1 : BinaryAlgebra S)).toMul) = _
  have h := R.extend_cls coords hunit (topAllowed hij) R.unit
  rw [← hunit, LinearEquiv.symm_apply_apply, first_unit] at h
  exact h

end
end HaltingLCS.QuadraticSelected

#print axioms HaltingLCS.QuadraticSelected.selected_exists_coordinates
#print axioms HaltingLCS.QuadraticSelected.diagonal_unit_section
