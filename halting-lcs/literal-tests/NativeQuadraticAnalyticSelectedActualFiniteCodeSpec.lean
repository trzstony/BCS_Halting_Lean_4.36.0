import NativeQuadraticAnalyticSelectedSpec
import NativeQuadraticAnalyticSelectedActualFiniteRootTests
import ActualTableRepresentatives
import Papers.LowTotalDegree.BCSHalting.PrecisionReplayedBinaryPair

set_option autoImplicit false
set_option synthInstance.checkSynthOrder false
set_option quotPrecheck false
set_option maxHeartbeats 1700000
set_option maxRecDepth 4000

namespace HaltingLCS.QuadraticSelected
open HaltingLCS.ActualCornerErrors
open HaltingLCS.LiteralTests
open Filter Matrix Papers.LowTotalDegree.BCSHalting
open HaltingLCS.LiteralTests HaltingLCS.SpectralRoots
open HaltingLCSExtendSplits HaltingLCSExtendGerm HaltingLCSExtendInput HaltingLCSExtendWords.Base
open HaltingLCSExtendCornerGerm HaltingLCSExtendTraceGerm AbstractBinarySpanAngle
open HaltingLCS.SpectralRoots.Section8FiniteTransfer
open BinaryAdaptedCoordinates BinarySpanTransport BinaryBLRRows CenterSignRounding
open TracialCenterInvariantL2 TracialHilbertAction HilbertSubgroupProjection
open TracialInvariantSignCorrection TracialUnitaryQuotient
open scoped Pointwise

noncomputable section
variable (T : ℕ → Spec) (r : ℕ) (hr : 4 < r)
variable (Ω : Ultrafilter ℕ) (dim : ℕ → ℕ)
variable (R : CornerRoots (Ω : Filter ℕ) dim (fun n => V1 (T n)) (fun n => V2 (T n))
  (manuscriptGeometry r hr))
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

abbrev baseIndex : Fin r := ⟨0, by omega⟩
abbrev spareInputIndex : Fin r := ⟨1, by omega⟩

theorem inputIndices_ne : baseIndex r hr ≠ spareInputIndex r hr := by
  intro he
  have h := congrArg Fin.val he
  change 0 = 1 at h
  omega

include hr in
theorem actualFiniteRankCard : 4 ≤ Fintype.card (Fin r) := by rw [Fintype.card_fin]; omega

def actualFiniteCodeSpec
    (hΩ : (Ω : Filter ℕ) ≤ atTop) (hRank : 10^(12 : ℕ) ≤ r)
    (hErg : centerSpace dim Ω Z ⊓ fixed (tracialIso dim Ω (P).subtype) ⊤ ≤ ℂ ∙ coeL2 dim Ω 1)
    (hd : ∀ᶠ n in (Ω : Filter ℕ), 0 < dim n)
    (U : (Matrix (Fin r) (Fin r) (ZMod 2))ˣ → Seqs dim)
    (hU : letI := diagonalRootSystem r hr eInput
      ∀ M, TracialUnitaryQuotient.q Ω dim (U M) = (P).subtype (B.hom M)) :
    letI := diagonalRootSystem r hr eInput
    TracialFiniteCodeLists.Spec dim Ω Z
      ↥(CorrectedCodeRootAction.code
        (Section8RootModuleReuse.roots (I := Fin r) (A := BinaryAlgebra S)
          (TracialCenterSignModule.signAction dim (Ω : Filter ℕ) Z (P).subtype hPres)
          (actualFiniteRankCard r hr))) :=
  letI := diagonalRootSystem r hr eInput
  letI : CharP (BinaryAlgebra S) 2 := ((algebraMap (ZMod 2) (BinaryAlgebra S)).charP_iff_charP 2).mp inferInstance
  let i := baseIndex r hr
  let j := spareInputIndex r hr
  let b : Columns (I := Fin r) := Pi.single j (1 : ZMod 2)
  have hCard := actualFiniteRankCard r hr
  have hrank : 10^(12 : ℕ) ≤ Fintype.card (Fin r) := by simpa only [Fintype.card_fin] using hRank
  have hb : b ≠ 0 := Section8Correction.basis_ne_zero j
  have hSum : (Pi.single i (1 : ZMod 2) : Columns (I := Fin r)) + b ≠ 0 := by
    intro he
    have hx := congrFun he i
    simp only [Pi.add_apply,Pi.single_eq_same,Pi.zero_apply] at hx
    exact one_ne_zero hx
  have hAB := PrecisionReplayedBinaryPair.independent_basis_pair (inputIndices_ne r hr)
  let F := LinearMap.range (first (S := S))
  have hOne : (1 : BinaryAlgebra S) ∈ F := ⟨basisDigit none,first_unit⟩
  let _ (n : ℕ) : Fintype (V1 (T n)) :=
    Fintype.ofEquiv _ (firstBasis (T n)).equivFun.symm.toEquiv
  let _ (n : ℕ) : Nonempty (TestPair r i × V1 (T n)) :=
    ⟨⟨⟨(i,j),inputIndices_ne r hr,(inputIndices_ne r hr).symm⟩,0⟩⟩
  let tests := actualVaryingRootTests T r hr Ω dim R coords hunit i
  let reps := actualTableOrbit (I := Fin r) (A := BinaryAlgebra S) (G := P) B dim Ω (P).subtype U hU i b
  spec (I := Fin r) (A := BinaryAlgebra S) (G := P) (J := J)
    (T := fun n => TestPair r i × V1 (T n)) B dim Ω Z (P).subtype hPres hΩ hrank hCard hErg hd
    i b hb hSum hAB F hOne (first_generates (S := S)) tests reps

end
end HaltingLCS.QuadraticSelected

#print axioms HaltingLCS.QuadraticSelected.actualFiniteCodeSpec
