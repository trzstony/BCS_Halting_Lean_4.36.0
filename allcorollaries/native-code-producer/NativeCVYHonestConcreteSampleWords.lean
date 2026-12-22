import NativeCVYHonestConcreteOrdinaryWords
import NativeCVYHonestSemantics
import NativeCVYHonestAnswersExact

/-! Specialize the exact honest word identities to the same ordinal
bijections and canonical affine directions as the actual CVY draws. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 520000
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

private theorem ordinaryWord_at (b : Bool)
    (l : LocalVerifierSampler.Line F₀ (manuscriptDim (n,b))) (i : Fin (2^e₀)) :
    linePoint (((fieldParams g₀).2,side (n,b)),
      ((ordinaryCodes S b).symm l).val,scalarAt (g₀,i.val)) =
      pointWord M (cv (label M) l (scalar M i)) := by
  let make (u : Word) := linePoint (((fieldParams g₀).2,side (n,b)),
    ((ordinaryCodes S b).symm l).val,u)
  have hscalar : scalarAt (g₀,i.val) = scalarAt (g₀,((E).scalar.symm (scalar M i)).val) :=
    congrArg (fun j => scalarAt (g₀,j)) (honestScalar_val S i).symm
  have hline : make (scalarAt (g₀,((E).scalar.symm (scalar M i)).val)) =
      pointWord M (cv (label M) l (scalar M i)) := ordinary_words S b l (scalar M i)
  exact (congrArg make hscalar).trans hline

theorem outer_words (bits : Word) (j : OQ S) (i : Fin (2^e₀)) :
    outerPointWord ((actualAssignment n bits,outerCode E j),i.val) =
      pointWord M (outerStart S j + scalar M i • outerSlope S j) := by
  cases j with
  | inl l =>
    have hSide : outerSide g₀ = side (n,false) := by simp only [outerSide, geometry]
    simpa only [outerPointWord, outerCode, codes, actualAssignment, stateFromWidth,
      actualGeom, Sum.elim_inl, ordinaryOuterPoint, hSide, outerStart, outerSlope,
      CanonicalVerifierLines.point] using! (ordinaryWord_at S false l i)
  | inr pair =>
    obtain ⟨a,v⟩ := pair
    let p : PointedSample := (g₀,(a.val,((E).outerPoint.symm v).val),i.val)
    let x : Point F₀ m₀ := concreteLocations M a
    have hM : (fieldParams p.1).2 = residueBoolWord M := congrArg Prod.snd (params_exact S L₀)
    have hX : (locations p.1).getD p.2.1.1 [] = pointWord M x :=
      location_lookup S a
    have hV : (outerSide p.1).2.getD p.2.1.2 [] = pointWord M v := outer_lookup S L₀ v
    have hU : scalarAt (p.1,p.2.2) = w (scalar M i) := honestScalar_readout S i
    have hw : pointedOuterPoint p = List.ofFn (w ∘ (x + scalar M i • v)) :=
      pointedOuterPoint_words M (d := m₀) p x v (scalar M i) hM hX hV hU
    simpa only [outerPointWord, outerCode, actualAssignment, stateFromWidth, actualGeom,
      Sum.elim_inr, p, pointWord, outerStart, outerSlope] using! hw

theorem actualOuterSamples (bits : Word) (j : OQ S) (i : Fin (2^e₀)) :
    NativeCVYHonestGrid.gridWord ((actualAssignment n bits).1.2,bits,
      outerPointWord ((actualAssignment n bits,outerCode E j),i.val)) =
      w ((outerPoly S bits j).eval (scalar M i)) :=
  actualOuterValue_exact S bits (outerCode E j) (outerStart S j) (outerSlope S j)
    (outer_words S bits j) i

theorem inner_words (r : Words) (a : AQ S) (i : Fin (2^e₀)) :
    innerPointWord (((g₀,r),(realAliceKey S a).2),i.val) =
      pointWord M ((localFrame S a).1 + scalar M i • (localFrame S a).2) := by
  cases a with
  | inl pair =>
    obtain ⟨j,l⟩ := pair
    have hSide : innerSide g₀ = side (n,true) := by simp only [innerSide, geometry]
    simpa only [innerPointWord, realAliceKey, codes, Sum.elim_inl, ordinaryInnerPoint,
      hSide, localFrame, CanonicalVerifierLines.point] using! (ordinaryWord_at S true l i)
  | inr triple =>
    obtain ⟨j,t,z⟩ := triple
    let p : ProbeSample := (g₀,((E).scalar.symm t).val,((E).innerPoint.symm z).val,i.val)
    have hM : fieldParams p.1 = (e₀,residueBoolWord M) := params_exact S L₀
    have hD : innerDim p.1 = s₀ := by simp only [p, innerDim, geometry]
    have hT : scalarAt (p.1,p.2.1) = w t := scalar_lookup S L₀ t
    have hZ : (innerSide p.1).2.getD p.2.2.1 [] = pointWord M z := inner_lookup S L₀ z
    have hU : scalarAt (p.1,p.2.2.2) = w (scalar M i) := honestScalar_readout S i
    have hw : hiddenProbePoint p = List.ofFn (w ∘ (momentPoint s₀ t + scalar M i • z)) :=
      hiddenProbePoint_words M (d := s₀) p t (scalar M i) z hM hD hT hZ hU
    simpa only [innerPointWord, realAliceKey, Sum.elim_inr, p, pointWord, localFrame] using! hw

end
end HaltingLCS.NativeCVYHonestConcrete

#print axioms HaltingLCS.NativeCVYHonestConcrete.actualOuterSamples
#print axioms HaltingLCS.NativeCVYHonestConcrete.inner_words
