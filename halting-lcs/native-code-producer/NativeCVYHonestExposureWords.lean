import NativeCVYHonestAnswers
import NativeCVYExposureExact

/-! The native honest answers are the manuscript's polynomial answers
under the actual scalar order and affine point exposures. The lookup
equalities are kept explicit here so the occurrence decoder can supply
them directly without needing identical implementations of the sampler. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

namespace HaltingLCS.NativeCVYHonestAnswers

open Turing.MultiTapeTM
open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting CVY Tuple
open HaltingLCS.NativeCVYPackets HaltingLCS.NativeCVYExposureGeometry
open HaltingLCS.NativeCVYDrawOccurrences (Outer)
open ProjectionPCPFieldBitNativePointCode
open ProjectionPCPFieldBitNativeCodec ProjectionPCPFieldBitNativeAffine
open HaltingLCS.NativeConcreteKernel
open NativeKernelPaddedInterpolation (Word Words)
open scoped BigOperators

noncomputable section

attribute [local instance] NativeConcreteKernel.nativeFintype NativeConcreteKernel.nativeDecEq
local notation "Bit" => ZMod 2
variable {k m s : ℕ} (M : Vector Bit (k+1))
variable [Fact (Irreducible (Modulus M))] [Fact (Modulus M).Monic] [Fact ((Modulus M).natDegree = k)]
variable [CharP (K M) 2]
local notation "Q" => K M
local notation "w" => wire M
local notation "q" => (2^k)
local notation "coeffLimit" => (Fintype.card Q - 1)


theorem affine_words {d : ℕ} (x v : Fin d → Q) (u : Q) :
    affineParameter ((residueBoolWord M,List.ofFn (w ∘ x),List.ofFn (w ∘ v)),w u) =
      List.ofFn (w ∘ (x + u • v)) := by
  apply List.ext_getElem (by simp [affineParameter])
  intro j hj hj'
  simp only [affineParameter,List.getElem_map,List.getElem_zip,List.getElem_ofFn,Function.comp_apply,
    affineCoordinate]
  rw [NativeKernelPaddedInterpolation.wire_mul,NativeKernelPaddedInterpolation.wire_add]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]

/-- Word-level companion of the ordinary point-code identity. The same
two endpoint lookups suffice; no point-code round trip is needed. -/
theorem linePoint_words {d : ℕ} (p : LineEval) (x y : Fin d → Q) (u : Q)
    (hM : p.1.1 = residueBoolWord M) (hU : p.2.2 = w u)
    (hX : p.1.2.2.getD (endpoints p).1 [] = List.ofFn (w ∘ x))
    (hY : p.1.2.2.getD (endpoints p).2 [] = List.ofFn (w ∘ y)) :
    linePoint p = List.ofFn (w ∘ (x + u • (y-x))) := by
  unfold linePoint
  dsimp only
  rw [hM,hU,hX,hY]
  have hd := HaltingLCS.NativeCVYExposureExact.difference_exact M y x
  change HaltingLCS.NativeCVYLines.pairDifference (List.ofFn (w ∘ y),List.ofFn (w ∘ x)) =
    List.ofFn (w ∘ (y-x)) at hd
  rw [hd,affine_words M]

theorem pointedOuterPoint_words {d : ℕ} (p : PointedSample) (x v : Fin d → Q) (u : Q)
    (hM : (fieldParams p.1).2 = residueBoolWord M)
    (hX : (locations p.1).getD p.2.1.1 [] = List.ofFn (w ∘ x))
    (hV : (outerSide p.1).2.getD p.2.1.2 [] = List.ofFn (w ∘ v))
    (hU : scalarAt (p.1,p.2.2) = w u) :
    pointedOuterPoint p = List.ofFn (w ∘ (x + u • v)) := by
  unfold pointedOuterPoint
  dsimp only
  rw [hM,hX,hV,hU,affine_words M]

theorem hiddenProbePoint_words {d : ℕ} (p : ProbeSample) (t u : Q) (z : Fin d → Q)
    (hM : fieldParams p.1 = (k,residueBoolWord M)) (hD : innerDim p.1 = d)
    (hT : scalarAt (p.1,p.2.1) = w t)
    (hZ : (innerSide p.1).2.getD p.2.2.1 [] = List.ofFn (w ∘ z))
    (hU : scalarAt (p.1,p.2.2.2) = w u) :
    hiddenProbePoint p = List.ofFn (w ∘ (momentPoint d t + u • z)) := by
  unfold hiddenProbePoint
  dsimp only
  rw [hM,hD,hT,hZ,hU,HaltingLCS.NativeCVYMoment.nativeMoment_exact,affine_words M]

/-- The checked point-code exposures determine the actual coordinate
words, once both endpoints have the verifier's uniform residue width. -/
theorem pointWords_of_code_eq {A B : PointWords}
    (hN : A.length = B.length) (hA : ∀ a ∈ A, a.length = k)
    (hB : ∀ b ∈ B, b.length = k) (hcode : nativePointCode A = nativePointCode B) :
    A = B := by
  have hL : A.flatten.length = B.flatten.length := by
    rw [HaltingLCS.NativeFieldMasks.length_flatten_fields k A hA,
      HaltingLCS.NativeFieldMasks.length_flatten_fields k B hB,hN]
  have hval : Cslib.BitString.lsbValue A.flatten = Cslib.BitString.lsbValue B.flatten := by
    rw [Cslib.BitString.lsbValue_eq_foldr_bit,Cslib.BitString.lsbValue_eq_foldr_bit]
    exact hcode
  have he := Cslib.BitString.lsbValue_injective hL hval
  calc
    A = HaltingLCS.NativeFieldMasks.splitFields k A.length A.flatten :=
      (HaltingLCS.NativeFieldMasks.splitFields_flatten k A hA).symm
    _ = HaltingLCS.NativeFieldMasks.splitFields k B.length B.flatten := by rw [hN,he]
    _ = B := HaltingLCS.NativeFieldMasks.splitFields_flatten k B hB


end
end HaltingLCS.NativeCVYHonestAnswers
