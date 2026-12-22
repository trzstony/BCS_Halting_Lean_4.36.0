import NativeGeneralComparisonAdapters
import NativeCVYHonestSemantics
import NativeHonestDualCatalogue

/-! Perfectness of the full-chart label vector on the actual canonical
native CVY law and the unchanged legal-view law. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000

namespace HaltingLCS.NativeGeneralComparison

open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting
open CVY CVY.Weighted
open CVYBase (Binary)
open HaltingLCSCodeView
open CVYFullWordWalk (eval)
open NativeCVYGeometryExact (Selected)
open NativeConcreteKernel (K)
open NativeCVYLines (manuscriptFieldBits manuscriptDim)
open NativeCVYDenseLocations (concreteLocations)
open NativeCVYHonestConcrete (aliceLinear bobLinear aliceLinear_eval bobLinear_eval mathematical_accepts)
open NativeCVYDrawTransport (actualReparam reparamDraw)
open NativeCVYTestExposure (nativeTest_commutes reparamTest)
open HaltingLCS.NativeCodeFourierWords (rowOf)
open HaltingLCS.NativeHonestDualCatalogue (rowVec_rowOf)
open ProjectionPCPFieldBitNativeCodec (Modulus)

noncomputable section

attribute [local instance] NativeConcreteKernel.nativeFintype NativeConcreteKernel.nativeDecEq

variable {n u : ℕ} (P : Selected n)
local notation "M" => P.modulus
local notation "F₀" => K M
local notation "m₀" => manuscriptDim (n,false)
local notation "s₀" => manuscriptDim (n,true)

local instance : Fact (Irreducible (Modulus M)) := ⟨P.irreducible⟩
local instance : Fact (Modulus M).Monic := ⟨P.monic⟩
local instance : Fact ((Modulus M).natDegree = manuscriptFieldBits n) := ⟨P.degree⟩

variable {R : Type} [Fintype R] {V : Views n R}

theorem native_valid_fourier (C : Chart F₀ s₀ V) (hC : C.lambda 1 = 1)
    (g : Binary u →ₗ[Bit] Word n) (hg : ∀ x r, restrict V r (g x) ∈ V.legal r)
    (p : PMF R) (ξ : PMF (Fin n))
    (w : CVYFullWordWalk.Word (Named C m₀))
    (hw : w ∈ (fourierLaw C ((combinedLaw V p ξ (concreteLocations M)
      (bitOuterDim_pos n) (bitInnerDim_pos n)).map
      (reparamCombined (V := V) M (actualReparam M)))).support) :
    eval (fun a => Multiplicative.ofAdd (labelOf C g hg (aliceLinear P) (bobLinear P) a)) w = 1 := by
  apply fourierWord_honest C g hg (aliceLinear P) (bobLinear P) _ _ hw
  intro x t ht
  obtain ⟨d,rfl⟩ := reparam_inl_support M (V := V) (actualReparam M) p ξ (concreteLocations M)
    (bitOuterDim_pos n) (bitInnerDim_pos n) ht
  have h := mathematical_accepts P (rowOf (g x)) C.lambda hC (reparamDraw M (actualReparam M) d)
  have htEq := nativeTest_commutes (s := s₀) M (concreteLocations M : Fin n → Point F₀ m₀) d
  erw [htEq] at h
  have ha (a : AliceQuestion F₀ n m₀ s₀) := aliceLinear_eval P (rowOf (g x)) a
  have hb (b : BobFieldQuestion F₀ n m₀ s₀) := bobLinear_eval P (rowOf (g x)) b
  simp only [rowVec_rowOf] at ha hb h
  have hA := funext ha
  have hB := funext hb
  erw [hA,hB]
  exact h

end
end HaltingLCS.NativeGeneralComparison

#print axioms HaltingLCS.NativeGeneralComparison.native_valid_fourier
