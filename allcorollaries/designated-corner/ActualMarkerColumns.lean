import ActualDiagonalGroup
import Section8FiniteTransferMarker

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 3700
open scoped commutatorElement

namespace HaltingLCS.ActualCornerErrors
open Filter Papers.LowTotalDegree.BCSHalting HaltingLCS.SpectralRoots
open HaltingLCSExtendSplits HaltingLCSExtendInput HaltingLCSExtendWords.Base
open HaltingLCSRootWords HaltingLCS.SteinbergExtension
open CenterSignRounding TracialUnitaryQuotient TracialCenterSignModule
open HaltingLCS.SpectralRoots.Section8FiniteTransferMarker

noncomputable section
variable {E S : Type} [AddCommGroup E] [Module (ZMod 2) E]
variable (r : ℕ) (hr : 4 < r) (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable (A : Input (manuscriptGeometry r hr) S E (GroupQuotient (Ω : Filter ℕ) dim))
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (dim i)))

def spareIndex : Index r := .inr (.inr ())

theorem allowed_spare (i : Fin r) : (manuscriptGeometry r hr).Allowed (.inl i) (spareIndex r) := by
  refine ⟨by simp [spareIndex],?_⟩
  change (0 : Fin 3) ≤ 2
  decide

def actualSpareRoot (i : Fin r) (a : BinaryAlgebra S) : GroupQuotient (Ω : Filter ℕ) dim :=
  (A.toBase.poly (allowed_spare r hr i) a).toMul

local notation "P" => diagonalSubgroup r hr A

/-- Use only the allowed top-to-top and top-to-spare roots. The full
index geometry is parabolic; a RootSystem on all its pairs would be
an unsupported extra assumption. -/
def actualMarkerColumns
    (hZ : ∀ i, actualSpareRoot r hr dim Ω A i (1 : BinaryAlgebra S) ∈ signSubgroup dim (Ω : Filter ℕ) Z) :
    letI := diagonalRootSystem r hr A
    MarkerColumns (I := Fin r) (A := BinaryAlgebra S) dim Ω Z (P).subtype := by
  letI := diagonalRootSystem r hr A
  refine { z := actualSpareRoot r hr dim Ω A, sign_one := hZ, other_commute := ?_, chain_one := ?_ }
  ·
    intro i j k hij hkj a
    change Commute (A.toBase.poly (topAllowed hij) a).toMul
      (A.toBase.poly (allowed_spare r hr k) (1 : BinaryAlgebra S)).toMul
    exact A.toBase.poly_commute (topAllowed hij) (allowed_spare r hr k)
      ⟨by simp [spareIndex], fun h => hkj (Sum.inl_injective h).symm⟩ a 1
  ·
    intro i j hij a
    change ⁅(A.toBase.poly (topAllowed hij) a).toMul,
      (A.toBase.poly (allowed_spare r hr j) (1 : BinaryAlgebra S)).toMul⁆ =
      (A.toBase.poly (allowed_spare r hr i) a).toMul
    simpa only [mul_one] using
      A.toBase.poly_product (topAllowed hij) (allowed_spare r hr j)
        (allowed_spare r hr i).1 a (1 : BinaryAlgebra S)

end
end HaltingLCS.ActualCornerErrors

#print axioms HaltingLCS.ActualCornerErrors.actualMarkerColumns
