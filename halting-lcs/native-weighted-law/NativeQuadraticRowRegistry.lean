import NativeQuadraticFiveFidelity
import NativeQuadraticRegistryNormalization
import NativeQuadraticFiveOccurrenceLaw
import NativeQuadraticAnalyticJoint

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 3000
open scoped BigOperators

namespace HaltingLCS.NativeQuadraticRowRegistry
open Papers.LowTotalDegree.BCSHalting
open HaltingGroupWitness CVY.Weighted
open HaltingLCS.LiteralTests (Root)
open HaltingLCS.NativeQuadraticAnalytic
open HaltingLCS.NativeRootMassArithmetic (LabelRecord value)
open HaltingLCS.NativeCoefficientProduct (interpret)
open HaltingLCS.NativeWordArrays HaltingLCS.NativeWordBasis
open HaltingLCS.NativeQuadraticFiveEmission (coeffWire coeffWire_interpret)
open HaltingLCS.NativeQuadraticDense (tileEquiv alphabetSize)
open CVYBase (Binary)

noncomputable section
variable {T : Wang.TileSet} {r : ℕ} {hr : 4 < r}
structure RowRegistry (T : Wang.TileSet) (r : ℕ) (hr : 4 < r) where
  rows : Root r hr → List LabelRecord
  widthExact : ∀ q a, a ∈ rows q → a.1.length = (words 4 (alphabetSize T.length)).length
  unique : ∀ q, ((rows q).map Prod.fst).Nodup
  positive : ∀ q a, a ∈ rows q → 0 < value a.2
  normalized : ∀ q, ((rows q).map (value ∘ Prod.snd)).sum = 1

variable (R : RowRegistry T r hr)

def rowLabel (q : Root r hr) (i : Fin (R.rows q).length) : V2 (A T) :=
  interpret (tileEquiv T.length) 4 ((R.rows q).get i).1

theorem rowLabel_injective (q : Root r hr) : Function.Injective (rowLabel R q) := by
  intro i j h
  have hi := R.widthExact q _ (List.get_mem _ i)
  have hj := R.widthExact q _ (List.get_mem _ j)
  have he := congrArg (coeffWire T) h
  simp only [rowLabel, coeffWire_interpret T _ hi, coeffWire_interpret T _ hj] at he
  let ei : Fin ((R.rows q).map Prod.fst).length := i.cast (List.length_map ..).symm
  let ej : Fin ((R.rows q).map Prod.fst).length := j.cast (List.length_map ..).symm
  have hh : ((R.rows q).map Prod.fst).get ei = ((R.rows q).map Prod.fst).get ej := by
    change ((R.rows q).map Prod.fst)[ei.val] = ((R.rows q).map Prod.fst)[ej.val]
    rw [List.getElem_map, List.getElem_map]
    exact he
  have heij : ei = ej := (List.Nodup.get_inj_iff (R.unique q)).mp hh
  exact Fin.ext (congrArg (fun k : Fin ((R.rows q).map Prod.fst).length => k.val) heij)

def rowWeight (q : Root r hr) (i : Fin (R.rows q).length) : ℚ≥0 :=
  ⟨value ((R.rows q).get i).2, (R.positive q _ (List.get_mem _ _)).le⟩

theorem rowWeight_total (q : Root r hr) : ∑ i, rowWeight R q i = 1 := by
  apply NNRat.coe_injective
  rw [NNRat.cast_sum, NNRat.cast_one]
  change (∑ i : Fin (R.rows q).length, (value ∘ Prod.snd) ((R.rows q).get i)) = 1
  rw [← List.sum_ofFn]
  rw [show (List.ofFn fun i => (value ∘ Prod.snd) ((R.rows q).get i)) = _ from
    List.ofFn_getElem_eq_map (R.rows q) (value ∘ Prod.snd)]
  exact R.normalized q

def rowPairRegistry : PairRegistry (A T) r hr where
  dim := (words 4 (alphabetSize T.length)).length
  coefficientCoordinates := (basis (tileEquiv T.length) 4).equivFun
  width q := (R.rows q).length
  label q := ⟨rowLabel R q, rowLabel_injective R q⟩
  law q := rationalLaw (rowWeight R q) (rowWeight_total R q)

theorem rowPairRegistry_rational (q : Root r hr) :
    HasRationalMass ((rowPairRegistry R).law q) :=
  hasRationalMass_rationalLaw (rowWeight R q) (rowWeight_total R q)

theorem rowPairRegistry_coordinates (q : Root r hr) (i : Fin (R.rows q).length) :
    codeVector (rowPairRegistry R) q i =
      HaltingLCS.NativeBinarySelection.rowVec (rowPairRegistry R).dim ((R.rows q).get i).1 := by
  unfold codeVector rowPairRegistry rowLabel interpret
  exact LinearEquiv.apply_symm_apply _ _


end
end HaltingLCS.NativeQuadraticRowRegistry
#print axioms HaltingLCS.NativeQuadraticRowRegistry.rowLabel_injective
#print axioms HaltingLCS.NativeQuadraticRowRegistry.rowWeight_total
#print axioms HaltingLCS.NativeQuadraticRowRegistry.rowPairRegistry_rational
#print axioms HaltingLCS.NativeQuadraticRowRegistry.rowPairRegistry_coordinates
