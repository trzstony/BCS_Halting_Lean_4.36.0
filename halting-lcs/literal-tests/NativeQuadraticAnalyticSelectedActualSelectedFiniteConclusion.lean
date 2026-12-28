import NativeQuadraticAnalyticSelectedMarkerTransfer
import NativeQuadraticAnalyticSelectedSpec
import NativeQuadraticAnalyticSelectedActualFiniteCodeSpec
import NativeQuadraticAnalyticSelectedActualGateQuotient
import ActualMarkerColumns

set_option autoImplicit false
set_option synthInstance.checkSynthOrder false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4500
open scoped Topology

namespace HaltingLCS.QuadraticSelected
open HaltingLCS.ActualCornerErrors
open HaltingLCS.LiteralTests
open Filter Matrix Papers.LowTotalDegree.BCSHalting
open HaltingLCS.DesignatedCorner HaltingLCS.LiteralTests
open HaltingLCS.DetectingSupport hiding BinaryAlgebra
open HaltingLCSRootWords HaltingLCSExtendSplits HaltingLCSExtendGerm
open HaltingLCSExtendInput HaltingLCSExtendWords.Base HaltingLCSExtendCornerGerm
open HaltingLCS.SpectralRoots AbstractBinarySpanAngle
open HaltingLCS.SpectralRoots.Section8FiniteTransfer Section8FiniteTransferMarker Section8FiniteTransferTiling
open CenterSignRounding TracialUnitaryQuotient TracialCenterSignModule TracialCenterInvariantL2
open TracialHilbertAction HilbertSubgroupProjection TracialInvariantSignCorrection

noncomputable section
variable (T : ℕ → Spec) (r : ℕ) (hr : 4 < r)
variable (Ω : Ultrafilter ℕ) (dim : ℕ → ℕ)
variable (R : CornerRoots (Ω : Filter ℕ) dim (fun n => V1 (T n)) (fun n => V2 (T n))
  (manuscriptGeometry r hr))
variable (hI : ∀ i a, R.includeD i a = firstInclude (T i) a)
variable (hU : ∀ i, R.unit i = firstUnit (T i))
variable (hB : ∀ i a b, R.beta i a b = coefficientProduct 2 2 a b)
variable {S : Type} (coords : Coordinates S ≃ₗ[ZMod 2] CoeffGerm (Ω : Filter ℕ) (fun n => V1 (T n)))
variable (hunit : coords (basisDigit none) = cls (Ω : Filter ℕ) (fun n => V1 (T n)) R.unit)
local notation "eInput" => R.extensionInput coords hunit
local notation "P" => diagonalSubgroup r hr eInput

variable (B : @BinaryLift (Fin r) (BinaryAlgebra S)
  (diagonalSubgroup r hr (R.extensionInput coords hunit)) _ _
  (diagonalRootSystem r hr (R.extensionInput coords hunit)) _ _)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (dim i)))
variable (hPres : PreservesSigns dim Ω Z
  (diagonalSubgroup r hr (R.extensionInput coords hunit)).subtype)
variable (mark : ∀ i, Mark (T i))

include hI hU hB hPres in
/-- Exact finite step for these varying selected corners. In particular
the finite gate set is the actual input polynomials, and the surviving
word is the distinguished input marker on the spare column. -/
theorem actual_selected_corner_periodic
    (hΩ : (Ω : Filter ℕ) ≤ atTop) (hRank : 10^(12 : ℕ) ≤ r)
    (hErg : centerSpace dim Ω Z ⊓ fixed (tracialIso dim Ω (P).subtype) ⊤ ≤ ℂ ∙ coeL2 dim Ω 1)
    (hd : ∀ᶠ n in (Ω : Filter ℕ), 0 < dim n)
    (U : (Matrix (Fin r) (Fin r) (ZMod 2))ˣ → Seqs dim)
    (hUq : letI := diagonalRootSystem r hr eInput
      ∀ M, TracialUnitaryQuotient.q Ω dim (U M) = (P).subtype (B.hom M))
    (hSigns : ∀ i, actualSpareRoot r hr dim Ω eInput i (1 : BinaryAlgebra S) ∈ signSubgroup dim (Ω : Filter ℕ) Z)
    (hKill : ∀ a : ∀ n, Rel (T n), (R.root (i0 r hr) (i1 r hr)
      (cls (Ω : Filter ℕ) (fun n => V2 (T n)) (fun n => relInclude (T n) (a n)))).toMul = 1)
    (hMark : (R.root (i0 r hr) (.inr (.inr ())) (cls (Ω : Filter ℕ) (fun n => V2 (T n))
      (actualMarkedCoeff T mark))).toMul ≠ 1) :
    ∀ᶠ n in (Ω : Filter ℕ), NativeQuadraticAnalytic.FiniteMarkedModel (T n).rels (mark n).val := by
  let _ := diagonalRootSystem r hr eInput
  let _ : CharP (BinaryAlgebra S) 2 := ((algebraMap (ZMod 2) (BinaryAlgebra S)).charP_iff_charP 2).mp inferInstance
  let i := baseIndex r hr
  let j := spareInputIndex r hr
  have hij : i ≠ j := inputIndices_ne r hr
  let _ (n : ℕ) : One (gateSpace (T n)) := gateSpaceOne (T n)
  have hCard : 4 ≤ Fintype.card (Fin r) := by rw [Fintype.card_fin]; omega
  let L := actualGateCoefficients T r hr Ω dim R hU coords hunit i j hij
  let C := actualMarkerColumns r hr dim Ω eInput Z hSigns
  let D := actualFiniteCodeSpec T r hr Ω dim R coords hunit B Z hPres hΩ hRank hErg hd U hUq
  let M := actualTableTransport B dim Ω (P).subtype U hUq i j
  apply NativeQuadraticAnalytic.eventually_finite_from_marker dim Ω Z (P).subtype hPres C B (fun n => (T n).A) (fun n => (T n).rels) (fun n => (mark n).val) (fun n => gateSpace (T n))
    (fun n => gateSpace_one (T n)) hCard hij L M D rfl hd (fun _ => rfl)
    (fun n p hp => gateSpace_support_rel (T n) p hp) (fun n => gateSpace_support_marker (T n) (mark n))
  · intro g
    exact actual_gate_product_root T r hr Ω dim R hI hB coords hunit hij g
  · intro p
    exact actual_gate_rel_root T r hr Ω dim R hI coords hunit p hKill
  · exact actual_gate_mark_survives T r hr Ω dim R hI coords hunit mark hMark

end
end HaltingLCS.QuadraticSelected

#print axioms HaltingLCS.QuadraticSelected.actual_selected_corner_periodic
