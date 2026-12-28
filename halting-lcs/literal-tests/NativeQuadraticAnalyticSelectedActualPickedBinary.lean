import NativeQuadraticAnalyticSelectedSpec
import NativeQuadraticAnalyticSelectedActualPickedData
import NativeQuadraticAnalyticSelectedActualDiagonalCoordinates
import ActualDiagonalBinaryLift

set_option autoImplicit false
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

theorem picked_binary_overlap (p : TopPair r) :
    Hom (elementaryTable r p) =
      (diagonalRoot r hr eInput p.val.1 p.val.2 p.property (1 : BinaryAlgebra S)).val :=
  (binaryHom_agrees_ambient_unit (Ω : Filter ℕ) T r hr dd Q hQ hQQ hne B V Pol E hE hE0 hPol hTab
    R inc un hName p).trans
    (diagonal_unit_section Ω T r hr (fun n => CornerBasisTransfer.rank (B n)) R coords hunit p.val.1 p.val.2 p.property).symm

variable (hPerm : Tendsto (fun i => permCornerBudget (T i) r hr ((actualAmplifiedAssignment T r hr mark dim (actualAmplificationNeed T) U₀ π) i) (Q i)) (Ω : Filter ℕ) (𝓝 0))

include hPerm in
theorem picked_binary_conj (σ : Permutations r) (i j : Fin r) (hij : i ≠ j) (a : BinaryAlgebra S) :
    Hom (permTable r σ) * (diagonalRoot r hr eInput i j hij a).val * (Hom (permTable r σ))⁻¹ =
      (diagonalRoot r hr eInput (σ i) (σ j) (σ.injective.ne hij) a).val := by
  exact binaryHom_extends_permutation (Ω : Filter ℕ) T r hr dd Q hQ hQQ hne B V Pol E hE hE0 hPol hTab
    R inc hName coords hunit
    (pickedPermutation_null Ω T r hr mark dim U₀ π Q hQ hQQ hne α hα hα0 hFirst hTab hPerm)
    σ (topAllowed hij) a

include hPerm in
def pickedBinaryLift :
    letI := diagonalRootSystem r hr eInput
    BinaryLift (I := Fin r) (A := BinaryAlgebra S) (G := actG) := by
  letI := diagonalRootSystem r hr eInput
  apply tableBinaryLift (C := BinaryAlgebra S) r hr Hom actG
  · exact picked_binary_overlap Ω T r hr mark dim U₀ π Q hQ hQQ hne B α hα hα0 hFirst hLit hChain hTab coords hunit
  · exact picked_binary_conj Ω T r hr mark dim U₀ π Q hQ hQQ hne B α hα hα0 hFirst hLit hChain hTab coords hunit hPerm

def pickedBinaryRepresentative (M : (Matrix (Fin r) (Fin r) (ZMod 2))ˣ) :
    TracialUnitaryQuotient.Seqs (fun i => CornerBasisTransfer.rank (B i)) :=
  fun n => compressedName T r hr dd Q B Pol n (.binary (unitToSL M))

theorem pickedBinaryRepresentative_eq (M : (Matrix (Fin r) (Fin r) (ZMod 2))ˣ) :
    letI := diagonalRootSystem r hr eInput
    TracialUnitaryQuotient.q (Ω : Filter ℕ) (fun n => CornerBasisTransfer.rank (B n))
      (pickedBinaryRepresentative T r hr mark dim U₀ π Q hQ hQQ B M) =
        (actG).subtype ((pickedBinaryLift Ω T r hr mark dim U₀ π Q hQ hQQ hne B α hα hα0 hFirst hLit hChain hTab coords hunit hPerm).hom M) :=
  rfl

end
end HaltingLCS.QuadraticSelected

#print axioms HaltingLCS.QuadraticSelected.pickedBinaryLift
#print axioms HaltingLCS.QuadraticSelected.pickedBinaryRepresentative_eq
