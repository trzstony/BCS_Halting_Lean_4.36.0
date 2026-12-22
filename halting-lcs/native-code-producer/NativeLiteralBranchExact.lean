import NativeActualLiteralLaw
import NativeScopedJointWire
import NativeNumericJoinEvidence
import NativeCodeJoinedEmitter

/-! The executable five-family block has the exact typed word payloads
and expectation, separately from the additive-code packets. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4800
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace HaltingLCS.NativeBasisParametricJoint

open Papers.LowTotalDegree.BCSHalting HaltingGroupWitness
open HaltingLCS.DetectingSupport
open HaltingLCS.NativeBasisParametricFive
open HaltingLCS.NativeLiteralBasisBridge
open HaltingLCS.NativeLiteralFiveEmission
open HaltingLCS.NativeLiteralFiveOccurrenceLaw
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
variable (mark : Row) (hm : mark.length = (words 16 (count T)).length)
variable (marks : Finset (Fin T.length))

local notation "rr" => manuscriptRank
local notation "hh" => manuscriptRank_gt
local notation "B" => nativeBases T rs hw he
local notation "R" => actualRowRegistry T rs hw he mark hm
local notation "D" => rowPairRegistry R
local notation "Q" => (count T,rs)

variable (hmark : HaltingLCS.NativeCoefficientProduct.interpret
    (HaltingLCS.NativeWordBasis.generatorEquiv T.length) 16 mark =
    HaltingLCS.LiteralTests.firstInclude T (literalMarker marks))
variable (models : (q : Root rr hh) → Model
  (codeVector (rowPairRegistry (actualRowRegistry T rs hw he mark hm)) q)
  ((rowPairRegistry (actualRowRegistry T rs hw he mark hm)).law q))

local notation "A" => actualNativeLiteralLaw T rs hw he mark hm marks hmark models
variable (encode : ∀ q : Root rr hh,
  CodeGen (actualNativeLiteralLaw T rs hw he mark hm marks hmark models).registry q ↪ Raw)

theorem liftedLiteralWord (s : Trial B rr hh) :
    HaltingLCS.NativeCodeWeightedJoin.renameWord (scopedWireEmbedding (A).registry encode)
      (jointWord (A).registry (A).bases (A).literal (.inl s)) =
        (wireWord B rr hh s).map liftPublicLetter := by
  rw [← actualLiteralWire T rs hw he mark hm s]
  simp only [HaltingLCS.NativeCodeWeightedJoin.renameWord, jointWord, rename,List.map_map]
  apply List.map_congr_left
  rintro ⟨p,v⟩ _
  change ((Sum.inl (publicWire (installModels R models) p) : Name),v) =
    ((Sum.inl (publicWire D p) : Name),v)
  rcases p with g | ⟨q,j⟩ <;> rfl

theorem exact_emitted_marker :
    HaltingLCS.NativeCodeWeightedJoin.renameWord (scopedWireEmbedding (A).registry encode)
      (nativeMarker A) =
      [liftPublicLetter (HaltingLCS.NativeLiteralFiveEmission.root
        HaltingLCS.NativeLiteralFiveEmission.markerPair mark false)] := by
  let q := HaltingLCS.LiteralTests.markerPair rr hh
  let i := (actualMarkIndex_exists T rs hw he mark hm).choose
  have hi : (((R).rows q).get i).1 = mark :=
    (actualMarkIndex_exists T rs hw he mark hm).choose_spec
  have hCoeff : coeffWire ((D).label q i) = (((R).rows q).get i).1 := by
    exact coeffWire_interpret T _ ((R).widthExact q _ (List.get_mem _ i))
  have hRoot : HaltingLCS.NativeRootRegistry.pairCode q =
      HaltingLCS.NativeLiteralFiveEmission.markerPair := rfl
  change [((Sum.inl (Sum.inl ((HaltingLCS.NativeRootRegistry.pairCode q).1,
    (HaltingLCS.NativeRootRegistry.pairCode q).2, coeffWire ((D).label q i))) : Name), false)] = _
  simp only [hCoeff,hi,hRoot,liftPublicLetter,HaltingLCS.NativeLiteralFiveEmission.root]

theorem fromDense_word_comes_from_trial (z : WeightedWord) (hz : z ∈ fromDense Q) :
    ∃ s : Trial B rr hh, z.1 = wireWord B rr hh s := by
  have hperm : (fromDense Q).Perm (canonicalWeighted T rr hh B) :=
    nativeWeighted_perm T rs hw he rr hh
  have hn : z ∈ canonicalWeighted T rr hh B := hperm.mem_iff.mp hz
  have h_one (f : HaltingLCS.LiteralTests.Family) (h : z ∈ weighted (canonicalBranch T rr hh B f)) :
      ∃ s : Trial B rr hh, z.1 = wireWord B rr hh s := by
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
    GoodRows (SentWord A (scopedWireEmbedding (A).registry encode)) ((fromDense Q).map liftPublicRow) := by
  intro z hz
  obtain ⟨w,hw',rfl⟩ := List.mem_map.mp hz
  obtain ⟨s,hs⟩ := fromDense_word_comes_from_trial T rs hw he w hw'
  refine ⟨fromDense_positive Q _ hw',.inl s,?_⟩
  rw [liftedLiteralWord T rs hw he mark hm marks hmark models encode s]
  exact congrArg (fun x => x.map liftPublicLetter) hs.symm

theorem nativeLiteralBranch_cost (c : HaltingLCS.NativeCodeWeightedJoin.Word Name → ℚ) :
    expect c ((fromDense Q).map liftPublicRow) =
      ∑ a : Trial B rr hh, weight B rr hh a *
        c (HaltingLCS.NativeCodeWeightedJoin.renameWord (scopedWireEmbedding (A).registry encode)
          (jointWord (A).registry (A).bases (A).literal (.inl a))) := by
  simp only [expect,List.map_map,Function.comp_def,liftPublicRow,
    HaltingLCS.NativeCodeWeightedJoin.value,rationalWeight]
  simpa only [rationalWeight, liftedLiteralWord T rs hw he mark hm marks hmark models encode] using
    dense_cost_exact rs hw he (fun w => c (w.map liftPublicLetter))

end
end HaltingLCS.NativeBasisParametricJoint

#print axioms HaltingLCS.NativeBasisParametricJoint.nativeLiteralBranch_cost
#print axioms HaltingLCS.NativeBasisParametricJoint.exact_emitted_marker
#print axioms HaltingLCS.NativeBasisParametricJoint.nativeLiteralBranch_good
