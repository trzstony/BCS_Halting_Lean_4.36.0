import NativeCVYConcreteLineInventory

/-! Exact endpoint and point lookup for ordinary CVY tests. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 900000

namespace HaltingLCS.NativeCVYConcreteExposure

open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting
open CVY Tuple CanonicalVerifierLines
open HaltingLCS.NativeCVYInventory HaltingLCS.NativeCVYExposureGeometry
open HaltingLCS.NativeCVYGeometryExact HaltingLCS.NativeCVYDenseLocations
open HaltingLCS.NativeConcreteKernel HaltingLCS.NativeCVYLines
open HaltingLCS.NativeCVYDrawOccurrences HaltingLCS.NativeCVYIndexedLaw
open HaltingLCS.NativeCVYConcreteCodes HaltingLCS.NativeCVYExposureExact
open HaltingLCS.NativeCVYPointLookup HaltingLCS.NativeCVYPackets
open HaltingLCS.NativeCVYTestExposure
open ProjectionPCPFieldBitNativeCodec ProjectionPCPFieldBitNativePointCode
open ProjectionPCPFieldBitNativeFieldLabel

attribute [local instance] HaltingLCS.NativeConcreteKernel.nativeFintype
  HaltingLCS.NativeConcreteKernel.nativeDecEq

noncomputable section

variable {n : ℕ} (S : Selected n)

local notation "M" => S.modulus
local notation "F₀" => K S.modulus
local notation "e₀" => manuscriptFieldBits n
local notation "m₀" => manuscriptDim (n,false)
local notation "s₀" => manuscriptDim (n,true)
local notation "L₀" => nativeLocations n
local notation "g₀" => geometry (n,L₀)
local notation "E" => codes S L₀

local instance : Fact (Irreducible (Modulus M)) := ⟨S.irreducible⟩
local instance : Fact (Modulus M).Monic := ⟨S.monic⟩
local instance : Fact ((Modulus M).natDegree = e₀) := ⟨S.degree⟩

attribute [local irreducible] geometry profile side countsOf ordinaryLines ambient scalars codes

#eval IO.eprintln "CVY exposure: semantic ordinary point lookup"
theorem ordinary_code (b : Bool) (l : LocalVerifierSampler.Line F₀ (manuscriptDim (n,b))) (t : F₀) :
    nativePointCode (linePoint (((fieldParams g₀).2,side (n,b)),
      ((ordinaryCodes S b).symm l).val,scalarAt (g₀,((E).scalar.symm t).val))) =
      (pointLabel (label M) (CanonicalVerifierLines.point (label M) l t)).val := by
  let p : LineEval := (((fieldParams g₀).2,side (n,b)),
    ((ordinaryCodes S b).symm l).val,scalarAt (g₀,((E).scalar.symm t).val))
  change nativePointCode (linePoint p) = _
  have hp : endpoints p = canonicalPair M S.monic S.degree l := line_lookup S b l
  apply ordinary_point_code M S.leading p l t
  · exact congrArg Prod.snd (params_exact S L₀)
  · exact scalar_lookup S L₀ t
  · change (side (n,b)).2.getD (endpoints p).1 [] = _
    rw [hp]
    have hi : (pointLabel (label M) (CanonicalVerifierLines.base (label M) l)).val =
        (canonicalPair M S.monic S.degree l).1 := by
      rw [CanonicalVerifierLines.base, Equiv.apply_symm_apply]
      rfl
    rw [← hi]
    exact sideAmbient_lookup S b (CanonicalVerifierLines.base (label M) l)
  · change (side (n,b)).2.getD (endpoints p).2 [] = _
    rw [hp]
    have hi : (pointLabel (label M) ((pointLabel (label M)).symm
        (CanonicalVerifierLines.second (label M) l))).val =
          (canonicalPair M S.monic S.degree l).2 := by
      rw [Equiv.apply_symm_apply]
      rfl
    rw [← hi]
    exact sideAmbient_lookup S b ((pointLabel (label M)).symm
      (CanonicalVerifierLines.second (label M) l))

theorem zeroMask : List.replicate (fieldParams g₀).1 false = wire M (0 : F₀) := by
  rw [congrArg Prod.fst (params_exact S L₀)]
  exact (HaltingLCS.NativeCVYComparisonMaps.wire_zero M).symm


end

end HaltingLCS.NativeCVYConcreteExposure

#print axioms HaltingLCS.NativeCVYConcreteExposure.ordinary_code
#print axioms HaltingLCS.NativeCVYConcreteExposure.zeroMask
