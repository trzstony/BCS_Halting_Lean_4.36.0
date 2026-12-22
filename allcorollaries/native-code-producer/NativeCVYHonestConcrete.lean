import NativeCVYHonestConcreteSampleWords

/-! Specialize the exact honest word identities to the same ordinal
bijections and canonical affine directions as the actual CVY draws. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency true

namespace HaltingLCS.NativeCVYHonestConcrete

open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting
open CVY Tuple
open CanonicalVerifierLines (pointLabel)
open ProjectionPCPFieldBitNativeCodec ProjectionPCPFieldBitNativePointCode
open ProjectionPCPFieldBitNativeFieldLabel
open HaltingLCS.NativeConcreteKernel HaltingLCS.NativeCVYGeometryExact
open HaltingLCS.NativeCVYDenseLocations HaltingLCS.NativeCVYInventory HaltingLCS.NativeCVYExposureGeometry
open HaltingLCS.NativeCVYLines HaltingLCS.NativeCVYConcreteCodes HaltingLCS.NativeCVYPointLookup
open HaltingLCS.NativeCVYExposureExact HaltingLCS.NativeCVYConcreteExposure
open HaltingLCS.NativeCVYIndexedLaw HaltingLCS.NativeCVYPackets HaltingLCS.NativeCVYTestExposure
open HaltingLCS.NativeCVYHonestAnswers HaltingLCS.NativeCVYHonestState
open HaltingLCS.NativeBinarySelection (rowVec)
open HaltingLCS.NativeKernelPaddedInterpolation (Word Words)
open scoped BigOperators

noncomputable section

attribute [local instance] NativeConcreteKernel.nativeFintype NativeConcreteKernel.nativeDecEq
variable {n : ℕ} (S : Selected n)
local notation "M" => S.modulus
local notation "F₀" => K M
local notation "e₀" => manuscriptFieldBits n
local notation "m₀" => manuscriptDim (n,false)
local notation "s₀" => manuscriptDim (n,true)
local notation "L₀" => nativeLocations n
local notation "g₀" => geometry (n,L₀)
local notation "E" => codes S L₀
local notation "w" => wire M
local notation "cv" => CanonicalVerifierLines.point

local instance : Fact (Irreducible (Modulus M)) := ⟨S.irreducible⟩
local instance : Fact (Modulus M).Monic := ⟨S.monic⟩
local instance : Fact ((Modulus M).natDegree = e₀) := ⟨S.degree⟩

private theorem outerPoly_degree (bits : Word) (j : OQ S) :
    (outerPoly S bits j).natDegree ≤ bitOuterDegree n :=
  (natDegree_restrictLine_le (gridPolynomial S bits) (outerStart S j) (outerSlope S j)).trans
    (bitGridInterpolation_degree (firstLabels M (grid_room M)) (concreteGridLabels n) (rowVec n bits))

private theorem alice_outerKey (a : AQ S) : (realAliceKey S a).1 = outerCode E (outerKey S a) := by
  cases a <;> rfl

theorem aliceAnswer_real (bits : Word) (a : AQ S) :
    aliceAnswer (actualAssignment n bits,realAliceKey S a) =
      (List.ofFn (fun i : Fin (s₀+1) => w (mathematicalAlice S bits a i))).flatten := by
  have hr := actual_coefficient_room S
  have hp := (outerPoly_degree S bits (outerKey S a)).trans_lt hr.2.2
  have hGrid := actualOuterSamples S bits (outerKey S a)
  rw [← alice_outerKey S a] at hGrid
  let p := outerPoly S bits (outerKey S a)
  let x := (localFrame S a).1
  let v := (localFrame S a).2
  let r : Words := List.ofFn (fun j : Fin (2^s₀) => w (p.coeff j.val))
  have hPoint (i : Fin (2^e₀)) : innerPointWord (((g₀,r),(realAliceKey S a).2),i.val) =
      List.ofFn (w ∘ (x + scalar M i • v)) := inner_words S r a i
  exact aliceAnswer_exact M (actualAssignment n bits) (realAliceKey S a) p x v
    (actual_width_positive (n := n)) (actualScalarFidelity S) rfl hr.1 hp hr.2.1 hGrid hPoint

theorem bobAnswer_real (bits : Word) (b : BQ S) :
    bobAnswer (actualAssignment n bits,realBobFieldKey S b) = w (mathematicalBob S bits b) := by
  cases b with
  | inl p =>
    obtain ⟨j,z⟩ := p
    have hr := actual_coefficient_room S
    have hp := (outerPoly_degree S bits j).trans_lt hr.2.2
    have hz : (innerSide (actualGeom n)).2.getD (pointLabel (label M) z).val [] = pointWord M z :=
      sideAmbient_lookup S true z
    change innerBob (actualAssignment n bits,outerCode E j,(pointLabel (label M) z).val) = _
    exact innerBob_exact M (actualAssignment n bits) (outerCode E j)
      (pointLabel (label M) z).val (outerPoly S bits j) z (actual_width_positive (n := n))
      (actualScalarFidelity S) rfl hr.1 hp (actualOuterSamples S bits j) hz
  | inr x =>
    have hx : (outerSide (actualGeom n)).2.getD (pointLabel (label M) x).val [] = pointWord M x :=
      sideAmbient_lookup S false x
    exact actualOuterBob_exact S bits (pointLabel (label M) x).val x hx

theorem bobBitAnswer_real (bits : Word) (i : Fin n) :
    bobAnswer (actualAssignment n bits,realBobKey S (.inr i)) = [bits.getD i.val false] := rfl

end
end HaltingLCS.NativeCVYHonestConcrete

#print axioms HaltingLCS.NativeCVYHonestConcrete.aliceAnswer_real
#print axioms HaltingLCS.NativeCVYHonestConcrete.bobAnswer_real
#print axioms HaltingLCS.NativeCVYHonestConcrete.bobBitAnswer_real

