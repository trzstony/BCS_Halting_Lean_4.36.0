import NativeQuadraticRegistryModel
import NativeQuadraticLiteralReindex
import NativeQuadraticFiveExpectedCost
import NativeQuadraticAnalyticSeparation

/-! The analytic replacement lemma receives the original five-family
law and the actual normalized marked coefficient registry. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 550000
set_option maxRecDepth 4800
namespace HaltingLCS.NativeQuadraticRowRegistry

open Papers.LowTotalDegree.BCSHalting HaltingGroupWitness
open HaltingLCS.NativeQuadraticAnalytic
open HaltingLCS.NativeLiteralFiveEmission (root manuscriptRank manuscriptRank_gt markerPair)
open HaltingLCS.NativeQuadraticFiveEmission
open HaltingLCS.NativeQuadraticFiveOccurrenceLaw (dense_cost_exact)
open HaltingLCS.NativeQuadraticBasisBridge
open HaltingLCS.NativeCoefficientRows (Row)
open HaltingLCS.NativeRootRegistry (pairCode countAt)
open HaltingLCS.NativeQuadraticRegistry
open HaltingLCS.NativeRootMassArithmetic (value)
open HaltingLCS.NativeStableRootCode (Model)
open HaltingLCS.NativeWordArrays (words)
open HaltingLCS.LiteralTests (Root)
open scoped BigOperators

noncomputable section
attribute [local irreducible] words manuscriptRank fromDense nativeBases actualRegistryRows
  actualReindexedLaw
variable (T : Wang.TileSet) (rs : List Row)
variable (hw : ∀ x ∈ rs, x.length = firstWidth T) (he : CorrectRows T rs)
variable (mark : Row) (hm : mark.length = (words 4 (count T)).length)

local notation "rr" => manuscriptRank
local notation "hh" => manuscriptRank_gt
local notation "B" => nativeBases T rs hw he
local notation "R" => actualRowRegistry T rs hw he mark hm
local notation "D" => rowPairRegistry R
local notation "lit" => actualReindexedLaw T rs hw he mark hm
local notation "markRoot" => QuadraticSelected.markerPair rr hh

theorem actualLiteralWire (s : Trial B rr hh) :
    (lit s).map (Prod.map (publicWire D) id) = wireWord T rr hh B s := by
  rw [wireWord_rawMap, ← actualReindexedLaw_exact T rs hw he mark hm s]
  simp only [rename,List.map_map]
  apply List.map_congr_left
  intro z _
  exact Prod.ext (publicWire_exact D z.1) rfl

theorem actualPublicLoad (q : Root rr hh) (i : Fin ((D).width q)) :
    publicLoad D B lit (.inr ⟨q,i⟩) ≤ 10 * ((D).law q i).toReal := by
  let a := (((R).rows q).get i).1
  have ha : coeffWire T ((D).label q i) = a :=
    coeffWire_interpret T _ ((R).widthExact q _ (List.get_mem _ i))
  have hf := dense_cost_exact rs hw he (fun w => (HaltingLCS.NativeRootRegistry.countAt (pairCode q) a w : ℚ))
  have hsum :
      publicLoad D B lit (.inr ⟨q,i⟩) =
        ((((fromDense (count T,rs)).map (fun t =>
          rationalWeight t * (HaltingLCS.NativeRootRegistry.countAt (pairCode q) a t.1 : ℚ))).sum : ℚ) : ℝ) := by
    rw [hf,publicLoad]
    push_cast
    apply Finset.sum_congr rfl
    intro s _
    rw [← actualLiteralWire T rs hw he mark hm s, ← ha, publicWire_occurrences]
  rw [hsum,rowPairRegistry_law_value R q i]
  exact_mod_cast actualRegistryRows_load T rs mark q i

private theorem markPairCode :
    pairCode markRoot = NativeLiteralFiveEmission.markerPair := rfl

theorem actualMarkIndex_exists :
    ∃ i : Fin ((D).width markRoot), (((R).rows markRoot).get i).1 = mark := by
  let rows := actualRegistryRows T rs mark markRoot
  change ∃ i : Fin rows.length, (rows.get i).1 = mark
  have h : mark ∈ rows.map Prod.fst := by
    change mark ∈ (actualRegistryRows T rs mark markRoot).map Prod.fst
    rw [actualRegistryRows_names T rs mark markRoot,labels_rows]
    exact (mem_labelRows (q := pairCode markRoot) (marker := NativeLiteralFiveEmission.markerPair)
      (p := (count T,mark,fromDense (count T,rs))) (a := mark)).mpr
      (Or.inr (Or.inr ⟨markPairCode,rfl⟩))
  obtain ⟨x,hx,hx'⟩ := List.mem_map.mp h
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hx
  exact ⟨i,(congrArg Prod.fst hi).trans hx'⟩

theorem actualMarkerMass (i : Fin ((D).width markRoot))
    (hi : (((R).rows markRoot).get i).1 = mark) : (1/4 : ℝ) ≤ ((D).law markRoot i).toReal := by
  have hflag : HaltingLCS.NativeQuadraticRegistry.adjoinedFlag (pairCode markRoot)
      NativeLiteralFiveEmission.markerPair (count T,mark,fromDense (count T,rs))
      (((R).rows markRoot).get i).1 = true := by
    rw [hi,markPairCode]
    simp [HaltingLCS.NativeQuadraticRegistry.adjoinedFlag]
  rw [rowPairRegistry_law_value R markRoot i]
  calc
    (1/4 : ℝ) = ((1/4 : ℚ) : ℝ) := by norm_num
    _ ≤ _ := Rat.cast_le.mpr (actualRegistryRows_mark_charge T rs mark markRoot i hflag)

private def selectedMarkIndex : Fin ((D).width markRoot) :=
  (actualMarkIndex_exists T rs hw he mark hm).choose

private theorem selectedMarkRow :
    (((R).rows markRoot).get (selectedMarkIndex T rs hw he mark hm)).1 = mark :=
  (actualMarkIndex_exists T rs hw he mark hm).choose_spec

attribute [local irreducible] selectedMarkIndex

private theorem installedInterpret {T₀ : Wang.TileSet} {r : ℕ} {hr : 4 < r}
    (R₀ : RowRegistry T₀ r hr)
    (models : (q : Root r hr) → Model (codeVector (rowPairRegistry R₀) q)
      ((rowPairRegistry R₀).law q)) :
    publicInterpret (installModels R₀ models) = publicInterpret (rowPairRegistry R₀) := by
  funext p
  rcases p with g | ⟨q,j⟩ <;> rfl

set_option maxHeartbeats 1100000 in
def actualQuadraticLiteralLaw (marks : Finset (Fin T.length))
    (hmark : HaltingLCS.NativeCoefficientProduct.interpret
      (HaltingLCS.NativeQuadraticDense.tileEquiv T.length) 4 mark =
      firstInclude (A T) (actualMark T marks))
    (models : (q : Root rr hh) → Model (codeVector D q) ((D).law q)) :
    QuadraticLiteralLaw T rr hh marks :=
  { registry := installModels R models
    bases := B
    rational := installModels_rational R models
    literal := lit
    interpret := by
      intro a
      rw [installedInterpret R models]
      exact actualReindexedLaw_exact T rs hw he mark hm a
    load := fun q j => actualPublicLoad T rs hw he mark hm q j
    markIndex := selectedMarkIndex T rs hw he mark hm
    markLabel := by
      change HaltingLCS.NativeCoefficientProduct.interpret
        (HaltingLCS.NativeQuadraticDense.tileEquiv T.length) 4
        (((R).rows markRoot).get (selectedMarkIndex T rs hw he mark hm)).1 = _
      rw [selectedMarkRow T rs hw he mark hm,hmark]
    markMass := actualMarkerMass T rs hw he mark hm _ (selectedMarkRow T rs hw he mark hm) }

end
end HaltingLCS.NativeQuadraticRowRegistry

#print axioms HaltingLCS.NativeQuadraticRowRegistry.actualQuadraticLiteralLaw
#print axioms HaltingLCS.NativeQuadraticRowRegistry.actualLiteralWire
#print axioms HaltingLCS.NativeQuadraticRowRegistry.actualPublicLoad
#print axioms HaltingLCS.NativeQuadraticRowRegistry.actualMarkerMass
