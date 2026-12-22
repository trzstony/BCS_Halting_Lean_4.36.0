import NativeBasisParametricJoint
import JoinedLaw
import RationalSupport
import NativeLiteralFiveFidelity
import NativeRootMassWeights

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 3200
open scoped BigOperators

/-! The exact semantic joint weighting accepts the same arbitrary bases
as the native five-family law, plus an explicitly chosen additive code
coordinate system. No assertion identifies this with the default law. -/

namespace HaltingLCS.NativeBasisParametricJoint

open Papers.LowTotalDegree.BCSHalting
open HaltingGroupWitness CVY.Weighted
open HaltingLCS.LiteralTests (Root V2 joinedWeight joinedWeight_pos joinedWeight_normalized
  massRat massRat_pos massRat_support_total supportedWeight supportedWeight_pos supportedWeight_sum)
open HaltingLCS.NativeBasisParametricFive
open HaltingLCS.NativeRootMassArithmetic (LabelRecord value)
open HaltingLCS.NativeCoefficientProduct (interpret)
open HaltingLCS.NativeWordArrays HaltingLCS.NativeWordBasis
open HaltingLCS.NativeLiteralFiveEmission (coeffWire_interpret)
open CVYBase (Binary)

noncomputable section
variable {T : Wang.TileSet} {r : ℕ} {hr : 4 < r}

structure RowRegistry (T : Wang.TileSet) (r : ℕ) (hr : 4 < r) where
  rows : Root r hr → List LabelRecord
  widthExact : ∀ q a, a ∈ rows q → a.1.length = (words 16 (10+2*T.length)).length
  unique : ∀ q, ((rows q).map Prod.fst).Nodup
  positive : ∀ q a, a ∈ rows q → 0 < value a.2
  normalized : ∀ q, ((rows q).map (value ∘ Prod.snd)).sum = 1

variable (R : RowRegistry T r hr)

def rowLabel (q : Root r hr) (i : Fin (R.rows q).length) : V2 T :=
  interpret (generatorEquiv T.length) 16 ((R.rows q).get i).1

theorem rowLabel_injective (q : Root r hr) : Function.Injective (rowLabel R q) := by
  intro i j h
  have hi := R.widthExact q _ (List.get_mem _ i)
  have hj := R.widthExact q _ (List.get_mem _ j)
  have he := congrArg (coeffWire (T := T)) h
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

def rowPairRegistry : PairRegistry T r hr where
  codeDim := (words 16 (10+2*T.length)).length
  coords := (basis (generatorEquiv T.length) 16).equivFun
  width q := (R.rows q).length
  label q := ⟨rowLabel R q, rowLabel_injective R q⟩
  law q := rationalLaw (rowWeight R q) (rowWeight_total R q)

theorem rowPairRegistry_rational (q : Root r hr) :
    HasRationalMass ((rowPairRegistry R).law q) :=
  hasRationalMass_rationalLaw (rowWeight R q) (rowWeight_total R q)

theorem rowPairRegistry_coordinates (q : Root r hr) (i : Fin (R.rows q).length) :
    codeVector (rowPairRegistry R) q i =
      HaltingLCS.NativeBinarySelection.rowVec (rowPairRegistry R).codeDim ((R.rows q).get i).1 := by
  unfold codeVector rowPairRegistry rowLabel interpret
  exact LinearEquiv.apply_symm_apply _ _

variable (D : PairRegistry T r hr) (S : Bases T)
variable (hD : ∀ q, HasRationalMass (D.law q))

def additiveLaw (q : Root r hr) :=
  (D.presentation q).relatorLaw

include hD in
theorem additiveLaw_rational (q : Root r hr) : HasRationalMass (additiveLaw D q) :=
  (D.presentation q).rationalLaw (hD q)

def additiveWeight (q : Root r hr) (w : CodeWord D q) : ℚ :=
  massRat (additiveLaw D q) (additiveLaw_rational D hD q) w.val

theorem additiveWeight_pos (q : Root r hr) (w : CodeWord D q) :
    0 < additiveWeight D hD q w :=
  massRat_pos (additiveLaw D q) (additiveLaw_rational D hD q) w

theorem additiveWeight_total (q : Root r hr) : ∑ w, additiveWeight D hD q w = 1 := by
  let : Fintype (additiveLaw D q).support :=
    (D.presentation q).finiteLaw.fintype
  exact massRat_support_total (additiveLaw D q) (additiveLaw_rational D hD q)

def jointWeight : JointTicket D S → ℚ :=
  joinedWeight (weight S r hr) (additiveWeight D hD)

theorem jointWeight_pos (a : JointTicket D S) : 0 < jointWeight D S hD a :=
  joinedWeight_pos _ _ (weight_pos S r hr) (additiveWeight_pos D hD) a

theorem jointWeight_total : ∑ a, jointWeight D S hD a = 1 :=
  joinedWeight_normalized _ _ (weight_sum S r hr) (additiveWeight_total D hD)

variable (literal : Trial S r hr → Word (PublicName D))

def supportMass (a : Set.range (jointWord D S literal)) : ℚ :=
  supportedWeight (jointWord D S literal) (jointWeight D S hD) a

theorem supportMass_pos (a : Set.range (jointWord D S literal)) :
    0 < supportMass D S hD literal a :=
  supportedWeight_pos _ _ (jointWeight_pos D S hD) a

end
end HaltingLCS.NativeBasisParametricJoint

#print axioms HaltingLCS.NativeBasisParametricJoint.rowLabel_injective
#print axioms HaltingLCS.NativeBasisParametricJoint.rowPairRegistry_coordinates
#print axioms HaltingLCS.NativeBasisParametricJoint.jointWeight_total
#print axioms HaltingLCS.NativeBasisParametricJoint.supportMass_pos
