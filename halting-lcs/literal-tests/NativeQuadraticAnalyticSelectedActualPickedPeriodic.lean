import NativeQuadraticAnalyticSelectedSpec
import NativeQuadraticAnalyticSelectedActualPickedBinary
import NativeQuadraticAnalyticSelectedActualSelectedFiniteConclusion
import NativeQuadraticAnalyticSelectedActualFiberMask

set_option autoImplicit false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.checkSynthOrder false
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
open scoped BigOperators Topology Matrix.Norms.Frobenius

namespace HaltingLCS.QuadraticSelected
open HaltingLCS.LiteralTests
open Filter Matrix Papers.LowTotalDegree.BCSHalting
open HaltingLCS.AuxiliaryGap
open HaltingLCS.DetectingSupport hiding BinaryAlgebra
open HaltingLCS.ActualCornerErrors
open HaltingLCSCornerBoundary HaltingLCSRootWords HaltingLCSExtendSplits
open HaltingLCSExtendCornerGerm HaltingLCSExtendTable HaltingLCSExtendSplits
open HaltingLCSExtendGerm HaltingLCSExtendInput HaltingLCSExtendWords.Base
open HaltingLCS.SpectralRoots HaltingLCS.SteinbergExtension AbstractBinarySpanAngle BinaryLinearElementary
open BaseRestrictionGap CornerBasisTransfer CornerWordTransport
open HaltingLCS.DesignatedCorner CenterSignRounding TracialUnitaryQuotient
open TracialCenterSignModule TracialCenterInvariantL2 TracialHilbertAction HilbertSubgroupProjection
open TracialInvariantSignCorrection

noncomputable section
variable (Ω : Ultrafilter ℕ)
variable (T : ℕ → Spec) (r : ℕ) (hr : 4 < r)
variable (mark : ∀ i, Mark (T i)) (dim : ℕ → ℕ)
variable (U₀ : ∀ i, JN (T i) r hr (mark i) → U (Fin (dim i)))
variable (π : ∀ i, PairRepr (D := Fin (dim i)) (T i) r hr)
local notation "nd" => actualAmplificationNeed T
local notation "dd" => dimensions dim (actualAmplificationNeed T)

variable (Q : ∀ i, Matrix (Fin (dimensions dim (actualAmplificationNeed T) i))
  (Fin (dimensions dim (actualAmplificationNeed T) i)) ℂ)
variable (hQ : ∀ i, (Q i).IsHermitian) (hQQ : ∀ i, Q i*Q i = Q i) (hne : ∀ i, Q i ≠ 0)
variable (B : ∀ i, CornerCoordinates (Q i))
variable (α : ℕ → ℝ) (hα : Tendsto α (Ω : Filter ℕ) (𝓝 0))
variable (hα0 : ∀ i, 0 ≤ α i)
variable (hFirst : ∀ i p a, boundary (Q i) ‖Q i‖
  (namedRoot (T i) r hr (actualAmplifiedAssignment T r hr mark dim (actualAmplificationNeed T) U₀ π i) p
    (firstInclude (T i) a)) ≤ α i)
variable (hLit : Tendsto (fun i => literalCornerBudget (T i) r hr ((actualAmplifiedAssignment T r hr mark dim (actualAmplificationNeed T) U₀ π) i) (Q i)) (Ω : Filter ℕ) (𝓝 0))
variable (hChain : ∀ p : Chain r hr, Tendsto (fun i => chainCornerBudget (T i) r hr ((actualAmplifiedAssignment T r hr mark dim (actualAmplificationNeed T) U₀ π) i) (Q i) p)
  (Ω : Filter ℕ) (𝓝 0))
variable (hTab : Tendsto (fun i => tableCornerBudget (T i) r hr ((actualAmplifiedAssignment T r hr mark dim (actualAmplificationNeed T) U₀ π) i) (Q i)) (Ω : Filter ℕ) (𝓝 0))

local notation "R" => pickedRootData Ω T r hr mark dim U₀ π Q hQ hQQ hne B α hα hα0 hFirst hLit hChain hTab
local notation "Hom" => pickedBinaryHom Ω T r hr mark dim U₀ π Q hQ hQQ hne B α hα hα0 hFirst hChain hTab
local notation "V" => actualAmplifiedAssignment T r hr mark dim (actualAmplificationNeed T) U₀ π
local notation "Pol" => pickedPolar T r hr mark dim U₀ π Q hQ hQQ
local notation "E" => pickedEdit T r hr mark dim U₀ π Q α
local notation "hE" => pickedEdit_null Ω T r hr mark dim U₀ π Q α hα hChain hTab
local notation "hE0" => pickedEdit_nonneg T r hr mark dim U₀ π Q α
local notation "hPol" => pickedPolar_edit T r hr mark dim U₀ π Q hQ hQQ hne α hα0 hFirst
local notation "hName" => pickedRootData_compatible Ω T r hr mark dim U₀ π Q hQ hQQ hne B α hα hα0 hFirst hLit hChain hTab
local notation "inc" => pickedRootData_include Ω T r hr mark dim U₀ π Q hQ hQQ hne B α hα hα0 hFirst hLit hChain hTab
local notation "un" => pickedRootData_unit Ω T r hr mark dim U₀ π Q hQ hQQ hne B α hα hα0 hFirst hLit hChain hTab

variable {S : Type} (coords : Coordinates S ≃ₗ[ZMod 2] CoeffGerm (Ω : Filter ℕ) (fun n => V1 (T n)))
variable (hunit : coords (basisDigit none) = cls (Ω : Filter ℕ) (fun n => V1 (T n)) (pickedRootData Ω T r hr mark dim U₀ π Q hQ hQQ hne B α hα hα0 hFirst hLit hChain hTab).unit)
local notation "eInput" => (R).extensionInput coords hunit
local notation "actG" => diagonalSubgroup r hr eInput

variable (hPerm : Tendsto (fun i => permCornerBudget (T i) r hr ((actualAmplifiedAssignment T r hr mark dim (actualAmplificationNeed T) U₀ π) i) (Q i)) (Ω : Filter ℕ) (𝓝 0))
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (CornerBasisTransfer.rank (B i))))
local notation "dimQ" => fun i : ℕ => CornerBasisTransfer.rank (B i)
local notation "φ" => (actG).subtype

include hPerm in
/-- The finite theorem consumes exactly the named polars of the prior
selected cut. No re-rounding or choice of a different rank corner is made. -/
theorem actual_picked_periodic
    (hΩ : (Ω : Filter ℕ) ≤ atTop) (hRank : 10^(12 : ℕ) ≤ r)
    (hAction : PreservesSigns dimQ Ω Z φ ∧
      (centerSpace dimQ Ω Z ⊓ fixed (tracialIso dimQ Ω φ) ⊤ ≤ ℂ ∙ coeL2 dimQ Ω 1) ∧
      ∀ i, actualSpareRoot r hr dimQ Ω eInput i 1 ∈ signSubgroup dimQ (Ω : Filter ℕ) Z)
    (hMark : ∀ᶠ i in (Ω : Filter ℕ), 1/8 ≤ markerAt (Q i)
      (HaltingGroupWitness.value (V i) (markerWord (T i) r hr (mark i)))) :
    ∀ᶠ i in (Ω : Filter ℕ), NativeQuadraticAnalytic.FiniteMarkedModel (T i).rels (mark i).val := by
  have hPos : ∀ᶠ i in (Ω : Filter ℕ), 0 < rank (B i) :=
    Eventually.of_forall (fun i => actual_corner_rank_pos (B i))
  let L := pickedBinaryLift Ω T r hr mark dim U₀ π Q hQ hQQ hne B α hα hα0 hFirst hLit hChain hTab coords hunit hPerm
  let U := pickedBinaryRepresentative T r hr mark dim U₀ π Q hQ hQQ B
  have hU := pickedBinaryRepresentative_eq Ω T r hr mark dim U₀ π Q hQ hQQ hne B α hα hα0 hFirst hLit hChain hTab coords hunit hPerm
  apply actual_selected_corner_periodic T r hr Ω dimQ R inc un
    (pickedRootData_beta Ω T r hr mark dim U₀ π Q hQ hQQ hne B α hα hα0 hFirst hLit hChain hTab)
    coords hunit L Z hAction.1 mark hΩ hRank hAction.2.1 hPos U hU hAction.2.2
  · exact picked_relator_killed Ω T r hr mark dim U₀ π Q hQ hQQ hne B α hα hα0 hFirst hLit hChain hTab
  · exact picked_marker_survives Ω T r hr mark dim U₀ π Q hQ hQQ hne B α hα hα0 hFirst hLit hChain hTab hMark

end
end HaltingLCS.QuadraticSelected

#print axioms HaltingLCS.QuadraticSelected.actual_picked_periodic
