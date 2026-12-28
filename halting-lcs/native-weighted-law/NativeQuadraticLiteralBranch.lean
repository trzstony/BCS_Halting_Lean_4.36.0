import NativeQuadraticActualLiteralLaw
import NativeQuadraticScopedWire
import NativeCodeJoinedEmitter
import NativeAssembleSupport
import NativeJoinedRenaming

/-! The executable five-family block has the exact typed word payloads
and expectation, separately from the additive-code packets. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4800
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace HaltingLCS.NativeQuadraticRowRegistry

open Papers.LowTotalDegree.BCSHalting HaltingGroupWitness
open HaltingLCS.DetectingSupport
open HaltingLCS.NativeQuadraticAnalytic
open HaltingLCS.NativeBasisParametricFive (WireName)
open HaltingLCS.NativeQuadraticBasisBridge
open HaltingLCS.NativeLiteralFiveEmission (root markerPair manuscriptRank manuscriptRank_gt WeightedWord)
open HaltingLCS.NativeQuadraticFiveEmission
open HaltingLCS.NativeQuadraticFiveOccurrenceLaw
open HaltingLCS.NativeQuadraticFiveOccurrenceLaw (dense_cost_exact)
open HaltingLCS.NativeCoefficientRows (Row)
open HaltingLCS.NativeWordArrays (words)
open HaltingLCS.NativeCodeJoinedEmitter (liftPublicRow liftPublicLetter)
open HaltingLCS.NativeCodeScopedTags (Name Raw)
open HaltingLCS.NativeCodeWeightedJoin (expect GoodRows)
open HaltingLCS.LiteralTests (Root)
open HaltingLCS.NativeStableRootCode (Model)
open scoped BigOperators

noncomputable section
attribute [local irreducible] words manuscriptRank nativeBases actualRegistryRows actualReindexedLaw
variable (T : Wang.TileSet) (rs : List Row)
variable (hw : ∀ x ∈ rs, x.length = firstWidth T) (he : CorrectRows T rs)
variable (mark : Row) (hm : mark.length = (words 4 (count T)).length)
variable (marks : Finset (Fin T.length))

local notation "rr" => manuscriptRank
local notation "hh" => manuscriptRank_gt
local notation "B" => nativeBases T rs hw he
local notation "R" => actualRowRegistry T rs hw he mark hm
local notation "D" => rowPairRegistry R
local notation "Q" => (count T,rs)

variable (hmark : HaltingLCS.NativeCoefficientProduct.interpret
    (HaltingLCS.NativeQuadraticDense.tileEquiv T.length) 4 mark =
    firstInclude (A T) (actualMark T marks))
variable (models : (q : Root rr hh) → Model
  (codeVector (rowPairRegistry (actualRowRegistry T rs hw he mark hm)) q)
  ((rowPairRegistry (actualRowRegistry T rs hw he mark hm)).law q))

local notation "LA" => actualQuadraticLiteralLaw T rs hw he mark hm marks hmark models
variable (encode : ∀ q : Root rr hh,
  CodeGen (actualQuadraticLiteralLaw T rs hw he mark hm marks hmark models).registry q ↪ Raw)

theorem liftedLiteralWord (s : Trial B rr hh) :
    HaltingLCS.NativeCodeWeightedJoin.renameWord (scopedWireEmbedding (LA).registry encode)
      (jointWord (LA).registry (LA).bases (LA).literal (.inl s)) =
        (wireWord T rr hh B s).map liftPublicLetter := by
  rw [← actualLiteralWire T rs hw he mark hm s]
  simp only [HaltingLCS.NativeCodeWeightedJoin.renameWord, jointWord, rename,List.map_map]
  apply List.map_congr_left
  rintro ⟨p,v⟩ _
  change ((Sum.inl (publicWire (installModels R models) p) : Name),v) =
    ((Sum.inl (publicWire D p) : Name),v)
  rcases p with g | ⟨q,j⟩ <;> rfl

theorem exact_emitted_marker :
    HaltingLCS.NativeCodeWeightedJoin.renameWord (scopedWireEmbedding (LA).registry encode)
      (jointMarker LA) =
      [liftPublicLetter (HaltingLCS.NativeLiteralFiveEmission.root
        HaltingLCS.NativeLiteralFiveEmission.markerPair mark false)] := by
  let q := QuadraticSelected.markerPair rr hh
  let i := (actualMarkIndex_exists T rs hw he mark hm).choose
  have hi : (((R).rows q).get i).1 = mark :=
    (actualMarkIndex_exists T rs hw he mark hm).choose_spec
  have hCoeff : coeffWire T ((D).label q i) = (((R).rows q).get i).1 := by
    exact coeffWire_interpret T _ ((R).widthExact q _ (List.get_mem _ i))
  have hRoot : HaltingLCS.NativeRootRegistry.pairCode q =
      HaltingLCS.NativeLiteralFiveEmission.markerPair := rfl
  change [((Sum.inl (Sum.inl ((HaltingLCS.NativeRootRegistry.pairCode q).1,
    (HaltingLCS.NativeRootRegistry.pairCode q).2, coeffWire T ((D).label q i))) : Name), false)] = _
  simp only [hCoeff,hi,hRoot,liftPublicLetter,HaltingLCS.NativeLiteralFiveEmission.root]

theorem fromDense_word_comes_from_trial (z : WeightedWord) (hz : z ∈ fromDense Q) :
    ∃ s : Trial B rr hh, z.1 = wireWord T rr hh B s := by
  have hperm : (fromDense Q).Perm (canonicalWeighted T rr hh B) :=
    nativeWeighted_perm T rs hw he rr hh
  have hn : z ∈ canonicalWeighted T rr hh B := hperm.mem_iff.mp hz
  have h_one (f : HaltingLCS.LiteralTests.Family) (h : z ∈ weighted (canonicalBranch T rr hh B f)) :
      ∃ s : Trial B rr hh, z.1 = wireWord T rr hh B s := by
    obtain ⟨v,hv,rfl⟩ := (weighted_support _ _).mp h
    simp only [canonicalBranch] at hv
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hv
    exact ⟨⟨f,s⟩,rfl⟩
  simp only [canonicalWeighted,List.mem_append] at hn
  rcases hn with (((h | h) | h) | h) | h
  · exact h_one .rel h
  · exact h_one .table h
  · exact h_one .comm h
  · exact h_one .mul h
  · exact h_one .perm h

theorem nativeLiteralBranch_good :
    GoodRows (fun w => ∃ a : JointTicket (LA).registry (LA).bases,
       HaltingLCS.NativeCodeWeightedJoin.renameWord (scopedWireEmbedding (LA).registry encode)
        (jointWord (LA).registry (LA).bases (LA).literal a) = w) ((fromDense Q).map liftPublicRow) := by
  intro z hz
  obtain ⟨w,hw',rfl⟩ := List.mem_map.mp hz
  obtain ⟨s,hs⟩ := fromDense_word_comes_from_trial T rs hw he w hw'
  refine ⟨fromDense_positive Q _ hw',.inl s,?_⟩
  rw [liftedLiteralWord T rs hw he mark hm marks hmark models encode s]
  exact congrArg (fun x => x.map liftPublicLetter) hs.symm

theorem nativeLiteralBranch_cost (c : HaltingLCS.NativeCodeWeightedJoin.Word Name → ℚ) :
    expect c ((fromDense Q).map liftPublicRow) =
      ∑ a : Trial B rr hh, weight B rr hh a *
        c (HaltingLCS.NativeCodeWeightedJoin.renameWord (scopedWireEmbedding (LA).registry encode)
          (jointWord (LA).registry (LA).bases (LA).literal (.inl a))) := by
  simp only [expect,List.map_map,Function.comp_def,liftPublicRow,
    HaltingLCS.NativeCodeWeightedJoin.value,rationalWeight]
  simpa only [rationalWeight, liftedLiteralWord T rs hw he mark hm marks hmark models encode] using
    dense_cost_exact rs hw he (fun w => c (w.map liftPublicLetter))

end
end HaltingLCS.NativeQuadraticRowRegistry

#print axioms HaltingLCS.NativeQuadraticRowRegistry.nativeLiteralBranch_cost
#print axioms HaltingLCS.NativeQuadraticRowRegistry.exact_emitted_marker
#print axioms HaltingLCS.NativeQuadraticRowRegistry.nativeLiteralBranch_good
