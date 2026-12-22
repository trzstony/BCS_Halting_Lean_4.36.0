import NativeCVYHonestExposureWords
import NativeCVYHonestSampleLaw
import NativeCVYConcreteLineInventory

/-! Match the field scalars and the two ordered endpoints of an executable
CVY ordinary line to the canonical direction used by the honest answers. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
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
open HaltingLCS.NativeCVYHonestAnswers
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

theorem honestScalar_val (i : Fin (2^e₀)) : ((E).scalar.symm (scalar M i)).val = i.val := by
  exact congrArg Fin.val ((label M).apply_symm_apply i)

theorem honestScalar_readout (i : Fin (2^e₀)) :
    scalarAt (g₀,i.val) = w (scalar M i) :=
  (congrArg (fun j => scalarAt (g₀,j)) (honestScalar_val S i)).symm.trans
    (scalar_lookup S L₀ (scalar M i))

theorem ordinary_words (b : Bool) (l : LocalVerifierSampler.Line F₀ (manuscriptDim (n,b))) (t : F₀) :
    linePoint (((fieldParams g₀).2,side (n,b)),
      ((ordinaryCodes S b).symm l).val,scalarAt (g₀,((E).scalar.symm t).val)) =
      pointWord M (cv (label M) l t) := by
  let p : LineEval := (((fieldParams g₀).2,side (n,b)),
    ((ordinaryCodes S b).symm l).val,scalarAt (g₀,((E).scalar.symm t).val))
  let x : Point F₀ (manuscriptDim (n,b)) := CanonicalVerifierLines.base (label M) l
  let y : Point F₀ (manuscriptDim (n,b)) :=
    (pointLabel (n := manuscriptDim (n,b)) (label M)).symm (CanonicalVerifierLines.second (label M) l)
  have hp : endpoints p = canonicalPair M S.monic S.degree l := line_lookup S b l
  have hM : p.1.1 = residueBoolWord M := congrArg Prod.snd (params_exact S L₀)
  have hU : p.2.2 = w t := scalar_lookup S L₀ t
  have hxi : (pointLabel (label M) x).val = (CanonicalVerifierLines.first (label M) l).val :=
    congrArg Fin.val ((pointLabel (n := manuscriptDim (n,b)) (label M)).apply_symm_apply
      (CanonicalVerifierLines.first (label M) l))
  have hyi : (pointLabel (label M) y).val = (CanonicalVerifierLines.second (label M) l).val :=
    congrArg Fin.val ((pointLabel (n := manuscriptDim (n,b)) (label M)).apply_symm_apply
      (CanonicalVerifierLines.second (label M) l))
  have hX : p.1.2.2.getD (endpoints p).1 [] = pointWord M x := by
    change (side (n,b)).2.getD (endpoints p).1 [] = pointWord M x
    rw [hp]
    change (side (n,b)).2.getD (CanonicalVerifierLines.first (label M) l).val [] = pointWord M x
    rw [← hxi]
    exact sideAmbient_lookup S b x
  have hY : p.1.2.2.getD (endpoints p).2 [] = pointWord M y := by
    change (side (n,b)).2.getD (endpoints p).2 [] = pointWord M y
    rw [hp]
    change (side (n,b)).2.getD (CanonicalVerifierLines.second (label M) l).val [] = pointWord M y
    rw [← hyi]
    exact sideAmbient_lookup S b y
  have hWord : linePoint p = List.ofFn (w ∘ (x + t • (y - x))) :=
    linePoint_words M (d := manuscriptDim (n,b)) p x y t hM hU hX hY
  exact hWord

end
end HaltingLCS.NativeCVYHonestConcrete

#print axioms HaltingLCS.NativeCVYHonestConcrete.honestScalar_readout
#print axioms HaltingLCS.NativeCVYHonestConcrete.ordinary_words
