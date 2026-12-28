import NativeQuadraticRowRegistry

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 3000
open scoped BigOperators

namespace HaltingLCS.NativeQuadraticRowRegistry
open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.LiteralTests (Root)
open HaltingLCS.NativeLiteralFiveEmission (Pair WireWord WeightedWord root manuscriptRank manuscriptRank_gt markerPair)
open HaltingLCS.NativeQuadraticFiveEmission HaltingLCS.NativeQuadraticBasisBridge
open HaltingLCS.NativeQuadraticFiveOccurrenceLaw
open HaltingLCS.NativeQuadraticAnalytic
open HaltingLCS.NativeBasisParametricFive (indexWire tableWire WireName)
open HaltingLCS.NativeWordArrays
open HaltingLCS.NativeCoefficientRows (Row)
open HaltingLCS.NativeRootRegistry (allPairs mem_allPairs pairCode countAt_eq_signed occurrencesOf_exact)
open HaltingLCS.NativeQuadraticRegistry
open HaltingLCS.NativeRootMassArithmetic (LabelRecord labelWeights integerLabels)

noncomputable section
variable (T : Wang.TileSet) (rs : List Row)
variable (hw : ∀ x ∈ rs, x.length = firstWidth T) (he : CorrectRows T rs)

local notation "rr" => manuscriptRank
local notation "hh" => manuscriptRank_gt
local notation "BB" => nativeBases T rs hw he
local notation "Q₀" => (count T,rs)

attribute [local irreducible] manuscriptRank words

private theorem wireWord_root_width (s : Trial BB rr hh) (q : Pair) (a : Row) (b : Bool)
    (hm : root q a b ∈ wireWord T rr hh BB s) : a.length = (words 4 (count T)).length := by
  unfold wireWord at hm
  obtain ⟨⟨name,sgn⟩,hmem,hn⟩ := List.mem_map.mp hm
  have hv := letter_valid BB rr hh s (name,sgn) hmem
  have hn' := congrArg Prod.fst hn
  cases name with
  | binary g =>
    change Sum.inr (tableWire rr g) = (Sum.inl (q.1,q.2,a) : WireName) at hn'
    cases hn'
  | root i j h x =>
    simp only [ValidName] at hv
    simp only [Prod.map_apply,rawWire,dite_eq_left hv,root] at hn'
    have ha := congrArg (fun p : ℕ × ℕ × Row => p.2.2) (Sum.inl.inj hn')
    change coeffWire T ⟨x,hv⟩ = a at ha
    rw [← ha, coeffWire, List.length_ofFn]

private theorem member_branch_word (f : HaltingLCS.LiteralTests.Family) (t : WeightedWord)
    (ht : t ∈ weighted (canonicalBranch T rr hh BB f)) :
    ∃ s : Trial BB rr hh, t.1 = wireWord T rr hh BB s := by
  obtain ⟨w,hw',rfl⟩ := (weighted_support _ _).mp ht
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hw'
  exact ⟨⟨f,z⟩,rfl⟩

private theorem member_native_word (t : WeightedWord) (ht : t ∈ fromDense Q₀) :
    ∃ s : Trial BB rr hh, t.1 = wireWord T rr hh BB s := by
  have hperm := nativeWeighted_perm T rs hw he rr hh
  have hm : t ∈ canonicalWeighted T rr hh BB := hperm.mem_iff.mp ht
  simp only [canonicalWeighted, List.mem_append] at hm
  rcases hm with (((h | h) | h) | h) | h
  · exact member_branch_word T rs hw he .rel t h
  · exact member_branch_word T rs hw he .table t h
  · exact member_branch_word T rs hw he .comm t h
  · exact member_branch_word T rs hw he .mul t h
  · exact member_branch_word T rs hw he .perm t h

variable (mark : Row)
local notation "regInput" => (count T,mark,fromDense Q₀)
local notation "lab" => (fun q => labels (pairCode q) markerPair regInput)

def actualRegistryRows (q : Root rr hh) : List LabelRecord :=
  labelWeights (literalBranches Q₀,pairCode q,lab q)

theorem actualRegistryRows_mem (q : Root rr hh) :
    (pairCode q, actualRegistryRows T rs mark q) ∈ literalRootLaws (Q₀,mark) := by
  unfold actualRegistryRows literalRootLaws
  refine List.mem_map.mpr ⟨(pairCode q,lab q), ?_, rfl⟩
  apply mem_registryFor.mpr
  exact ⟨mem_allPairs.mpr ⟨q,rfl⟩,rfl⟩

theorem actualRegistryRows_names (q : Root rr hh) :
    (actualRegistryRows T rs mark q).map Prod.fst = (lab q).map Prod.fst := by
  simp only [actualRegistryRows, labelWeights, NativeRootMassArithmetic.normalize, integerLabels, List.map_map,
    Function.comp_def]

include hw he in
theorem actualRegistryRows_width (hm : mark.length = (words 4 (count T)).length)
    (q : Root rr hh) (x : LabelRecord) (hx : x ∈ actualRegistryRows T rs mark q) :
    x.1.length = (words 4 (count T)).length := by
  have h : x.1 ∈ ((lab q).map Prod.fst) := by
    rw [← actualRegistryRows_names T rs mark q]
    exact List.mem_map_of_mem hx
  have hl : x.1 ∈ labelRows (pairCode q) markerPair regInput := by
    simpa only [labels_rows] using h
  rcases mem_labelRows.mp hl with ⟨t,ht,hu⟩ | h₁ | ⟨_,h₂⟩
  · obtain ⟨s, hs⟩ := member_native_word T rs hw he t ht
    rw [countAt_eq_signed, occurrencesOf_exact] at hu
    by_cases h : 0 < t.1.count (root (pairCode q) x.1 false)
    · have h' := List.count_pos_iff.mp h
      rw [hs] at h'
      exact wireWord_root_width T rs hw he s _ _ _ h'
    · have h' : 0 < t.1.count (root (pairCode q) x.1 true) := by omega
      have h'' := List.count_pos_iff.mp h'
      rw [hs] at h''
      exact wireWord_root_width T rs hw he s _ _ _ h''
  · rw [h₁]
    exact one4_width _
  · rwa [h₂]

attribute [local irreducible] actualRegistryRows literalRootLaws

theorem actualRegistryRows_positive (q : Root rr hh) (a : LabelRecord)
    (ha : a ∈ actualRegistryRows T rs mark q) : 0 < NativeRootMassArithmetic.value a.2 := by
  have h := actualRegistryRows_mem T rs mark q
  exact literalRootLaws_positive (Q₀,mark) (pairCode q, actualRegistryRows T rs mark q) h a ha

theorem actualRegistryRows_normalized (q : Root rr hh) :
    ((actualRegistryRows T rs mark q).map (NativeRootMassArithmetic.value ∘ Prod.snd)).sum = 1 := by
  have h := actualRegistryRows_mem T rs mark q
  exact literalRootLaws_normalized (Q₀,mark) (pairCode q, actualRegistryRows T rs mark q) h

def actualRowRegistry (hm : mark.length = (words 4 (count T)).length) : RowRegistry T rr hh where
  rows := actualRegistryRows T rs mark
  widthExact := actualRegistryRows_width T rs hw he mark hm
  unique q := by rw [actualRegistryRows_names]; exact labels_nodup _ _ _
  positive := actualRegistryRows_positive T rs mark
  normalized := actualRegistryRows_normalized T rs mark

end
end HaltingLCS.NativeQuadraticRowRegistry
#print axioms HaltingLCS.NativeQuadraticRowRegistry.actualRowRegistry
