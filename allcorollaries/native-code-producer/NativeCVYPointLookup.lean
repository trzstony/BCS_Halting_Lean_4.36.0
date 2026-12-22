import NativeCVYConcreteCodes
import NativeCVYExposureExact

/-! Runtime array lookups at the finite semantic ordinal of a point or
parameter retrieve precisely its canonical residue-word encoding. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000

namespace HaltingLCS.NativeCVYPointLookup

open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting
open CVY Tuple CanonicalVerifierLines
open HaltingLCS.NativeCVYInventory HaltingLCS.NativeCVYExposureGeometry
open HaltingLCS.NativeCVYGeometryExact HaltingLCS.NativeCVYDenseLocations
open HaltingLCS.NativeConcreteKernel HaltingLCS.NativeCVYLines
open HaltingLCS.NativeCVYDrawOccurrences HaltingLCS.NativeCVYIndexedLaw
open HaltingLCS.NativeCVYConcreteCodes HaltingLCS.NativeCVYExposureExact
open ProjectionPCPFieldBitNativeCodec ProjectionPCPFieldBitNativePointCode
open ProjectionPCPFieldBitNativeFieldLabel

attribute [local instance] HaltingLCS.NativeConcreteKernel.nativeFintype
  HaltingLCS.NativeConcreteKernel.nativeDecEq

noncomputable section

variable {n : ℕ} (S : Selected n) (loc : List PointWords)

local notation "F₀" => K S.modulus
local notation "e₀" => manuscriptFieldBits n
local notation "m₀" => manuscriptDim (n,false)
local notation "s₀" => manuscriptDim (n,true)
local notation "g₀" => geometry (n,loc)
local notation "E" => codes S loc
local notation "M" => S.modulus

local instance : Fact (Irreducible (Modulus M)) := ⟨S.irreducible⟩
local instance : Fact (Modulus M).Monic := ⟨S.monic⟩
local instance : Fact ((Modulus M).natDegree = e₀) := ⟨S.degree⟩

theorem params_exact : fieldParams g₀ = (e₀,residueBoolWord M) := by
  change (e₀,modulusWord n) = _
  rw [modulus_eq S]

private theorem ofFn_getD {A : Type} {a : ℕ} (f : Fin a → A) (i : Fin a) (fallback : A) :
    (List.ofFn f).getD i.val fallback = f i := by
  rw [List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]

theorem scalar_lookup (t : F₀) :
    scalarAt (g₀,((E).scalar.symm t).val) = wire M t := by
  change (fieldWords g₀).getD ((label M) t).val [] = _
  rw [fieldWords_order S,ofFn_getD]
  exact congrArg (wire M) ((label M).symm_apply_apply t)

theorem scalar_index_nonzero (t : F₀) :
    ((E).scalar.symm t).val = 0 ↔ t = 0 := by
  refine ⟨?_,fun h => by rw [h,(E).zero_code]⟩
  intro h
  apply (E).scalar.symm.injective
  apply Fin.ext
  rw [h,(E).zero_code]

theorem pointDecode_index (d : ℕ) (v : Point F₀ d) :
    ((pointDecode M d).symm v).val = (pointLabel (label M) v).val := by
  rw [← pointDecode_value M (d := d) ((pointDecode M d).symm v),
    Equiv.apply_symm_apply]

theorem outer_lookup (v : Point F₀ m₀) :
    (outerSide g₀).2.getD ((E).outerPoint.symm v).val [] = pointWord M v := by
  change (outerSide g₀).2.getD ((pointDecode M m₀).symm v).val [] = _
  rw [outerPoints_order S,ofFn_getD, Equiv.apply_symm_apply]
  rfl

theorem inner_lookup (z : Point F₀ s₀) :
    (innerSide g₀).2.getD ((E).innerPoint.symm z).val [] = pointWord M z := by
  change (innerSide g₀).2.getD ((pointDecode M s₀).symm z).val [] = _
  rw [innerPoints_order S,ofFn_getD, Equiv.apply_symm_apply]
  rfl

theorem location_lookup (i : Fin n) :
    (locations (geometry (n,nativeLocations n))).getD i.val [] = pointWord M (concreteLocations M i) := by
  change (nativeLocations n).getD i.val [] = _
  rw [nativeLocations_exact M,ofFn_getD]
  rfl

theorem innerDim_exact : innerDim g₀ = s₀ := rfl

attribute [local irreducible] codes geometry pointedOuterPoint hiddenProbePoint

theorem pointed_code (i : Fin n) (v : Point F₀ (bitOuterDim n)) (t : F₀) :
    nativePointCode (pointedOuterPoint (geometry (n,nativeLocations n),
      (i.val,((codes S (nativeLocations n)).outerPoint.symm v).val),
      ((codes S (nativeLocations n)).scalar.symm t).val)) =
      (pointLabel (label M) (concreteLocations M i + t • v)).val := by
  let p : PointedSample := (geometry (n,nativeLocations n),
    (i.val,((codes S (nativeLocations n)).outerPoint.symm v).val),
    ((codes S (nativeLocations n)).scalar.symm t).val)
  change nativePointCode (pointedOuterPoint p) = _
  refine pointed_point_code M S.leading p (concreteLocations M i) v t ?_ ?_ ?_ ?_
  · exact congrArg Prod.snd (params_exact S (nativeLocations n))
  · exact location_lookup S i
  · exact outer_lookup S (nativeLocations n) v
  · exact scalar_lookup S (nativeLocations n) t

theorem hidden_code (t u : F₀) (z : Point F₀ s₀) :
    nativePointCode (hiddenProbePoint (g₀,((E).scalar.symm t).val,
      ((E).innerPoint.symm z).val,((E).scalar.symm u).val)) =
      (pointLabel (label M) (probePoint t z u)).val :=
  hidden_point_code M S.leading _ _ _ _ (params_exact S loc) (innerDim_exact (n := n) loc)
    (scalar_lookup S loc t) (inner_lookup S loc z) (scalar_lookup S loc u)

end

end HaltingLCS.NativeCVYPointLookup

#print axioms HaltingLCS.NativeCVYPointLookup.pointed_code
#print axioms HaltingLCS.NativeCVYPointLookup.hidden_code
