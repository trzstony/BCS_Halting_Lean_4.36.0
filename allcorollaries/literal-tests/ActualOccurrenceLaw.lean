import PairLabels

set_option autoImplicit false
open scoped BigOperators

namespace HaltingLCS.LiteralTests

open Papers.LowTotalDegree.BCSHalting
open HaltingLCSExtendSplits HaltingLCSRootWords HaltingGroupWitness CVYFullRelatorAveraging
open HaltingLCS.DetectingSupport

noncomputable section
variable (T : Wang.TileSet) (r : ℕ) (hr : 4 < r)
variable (mark : Finset (Fin T.length)) (q : Root r hr)

abbrev Label := ↥(pairLabels r hr (T := T) mark q)

local instance : DecidableEq (Label T r hr mark q) := Classical.decEq _

theorem occurrence_mem_labels (s : ActualSeed T r hr)
    (l : BinaryAlgebra (TilingGenerator T.length) × Bool)
    (hl : l ∈ pairOccurrences q (wordFor T r hr s)) :
    l.1 ∈ pairLabels r hr (T := T) mark q := by
  classical
  unfold pairLabels sampledCoeffs
  exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _,
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩)⟩)

def labelledOccurrences (s : ActualSeed T r hr) : List (Label T r hr mark q × Bool) :=
  (pairOccurrences q (wordFor T r hr s)).attach.map
    (fun l => (⟨l.val.1, occurrence_mem_labels T r hr mark q s l.val l.property⟩, l.val.2))

theorem labelledOccurrences_length (s : ActualSeed T r hr) :
    (labelledOccurrences T r hr mark q s).length ≤ 5 := by
  unfold labelledOccurrences
  rw [List.length_map, List.length_attach]
  exact (pairOccurrences_length _ _).trans (actualWords_length T r hr s.1 s.2)

def actualOccurrenceMass (a : Label T r hr mark q) : ℚ :=
  ∑ s : ActualSeed T r hr, seedWeight r hr _ _ _ s *
    (occurrences a (labelledOccurrences T r hr mark q s) : ℚ)

theorem actualOccurrenceMass_nonneg (a : Label T r hr mark q) :
    0 ≤ actualOccurrenceMass T r hr mark q a :=
  Finset.sum_nonneg fun s _ => mul_nonneg (seedWeight_pos r hr _ _ _ s).le (by positivity)

theorem actualOccurrence_total_le :
    (∑ a, actualOccurrenceMass T r hr mark q a) ≤ 5 := by
  have h := HaltingLCSOccurrenceReplacement.occurrence_total_le
    (labelledOccurrences T r hr mark q) (fun s => (seedWeight r hr _ _ _ s : ℝ))
    (fun s => by exact_mod_cast (seedWeight_pos r hr _ _ _ s).le)
    (by exact_mod_cast (seedWeight_normalized r hr (relLaw T).Seed (firstLaw T).Seed
      ((firstLaw T).Seed × (firstLaw T).Seed))) 5 (labelledOccurrences_length T r hr mark q)
  unfold HaltingLCSOccurrenceReplacement.occurrenceMass at h
  have hcast : ((∑ a, actualOccurrenceMass T r hr mark q a : ℚ) : ℝ) ≤ 5 := by
    simpa only [actualOccurrenceMass, Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast, Nat.cast_ofNat] using h
  exact_mod_cast hcast

theorem some_sampled_at_each_pair : ∃ s : ActualSeed T r hr,
    (labelledOccurrences T r hr mark q s).length = 4 := by
  classical
  let a : (firstLaw T).Seed × (firstLaw T).Seed := Classical.choice inferInstance
  let testPair : Compat r hr := ⟨(q,q), q.property.1.symm, q.property.1⟩
  let s : ActualSeed T r hr := ⟨.comm, testPair, a, a⟩
  refine ⟨s, ?_⟩
  unfold labelledOccurrences
  rw [List.length_map, List.length_attach]
  change (pairOccurrences q (compatibleWord q.val.1 q.val.2 q.val.1 q.val.2
    q.property q.property (secondCoeff T a) (secondCoeff T a))).length = 4
  rw [pairOccurrences_self]
  rfl

theorem actualOccurrence_total_pos :
    0 < ∑ a, actualOccurrenceMass T r hr mark q a := by
  unfold actualOccurrenceMass
  rw [Finset.sum_comm]
  obtain ⟨s, hs⟩ := some_sampled_at_each_pair T r hr mark q
  apply Finset.sum_pos'
  · intro s' _
    exact Finset.sum_nonneg fun a _ => mul_nonneg (seedWeight_pos r hr _ _ _ s').le (by positivity)
  · refine ⟨s, Finset.mem_univ _, ?_⟩
    rw [← Finset.mul_sum]
    apply mul_pos (seedWeight_pos r hr _ _ _ s)
    have hx := occurrence_expansion (labelledOccurrences T r hr mark q s) (fun _ => (1 : ℝ))
    have ht : ∑ a, (occurrences a (labelledOccurrences T r hr mark q s) : ℝ) = 4 := by
      norm_num [List.map_const, List.sum_replicate, hs] at hx
      exact hx.symm
    have hp : 0 < ∑ a, (occurrences a (labelledOccurrences T r hr mark q s) : ℝ) := by
      rw [ht]
      norm_num
    exact_mod_cast hp

def adjoinedLabels : Finset (Label T r hr mark q) := by
  classical
  exact Finset.univ.filter fun (a : Label T r hr mark q) => a.val ∈ adjoinedCoeffs r hr (T := T) mark q

theorem adjoinedLabels_nonempty : (adjoinedLabels T r hr mark q).Nonempty := by
  classical
  have ho := one_mem_adjoinedCoeffs r hr (T := T) mark q
  let a : Label T r hr mark q := ⟨1, Finset.mem_union_right _ ho⟩
  unfold adjoinedLabels
  exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ho⟩⟩

theorem adjoinedLabels_card : (adjoinedLabels T r hr mark q).card ≤ 2 := by
  classical
  calc
    _ ≤ (adjoinedCoeffs r hr (T := T) mark q).card := by
      apply Finset.card_le_card_of_injOn Subtype.val
      · intro a ha
        exact (Finset.mem_filter.mp (show a ∈ _ from ha)).2
      · exact Subtype.val_injective.injOn
    _ ≤ 2 := adjoinedCoeffs_card r hr (T := T) mark q

theorem mass_pos_or_adjoined (a : Label T r hr mark q) :
    0 < actualOccurrenceMass T r hr mark q a ∨ a ∈ adjoinedLabels T r hr mark q := by
  classical
  rcases Finset.mem_union.mp a.property with h | h
  · apply Or.inl
    obtain ⟨s, _, h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨l, hl, he⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    have hmem : (a, l.2) ∈ labelledOccurrences T r hr mark q s := by
      apply List.mem_map.mpr
      refine ⟨⟨l, hl⟩, List.mem_attach _ _, ?_⟩
      exact Prod.ext (Subtype.ext he) rfl
    apply Finset.sum_pos'
    · intro s' _
      exact mul_nonneg (seedWeight_pos r hr _ _ _ s').le (by positivity)
    · refine ⟨s, Finset.mem_univ _, mul_pos (seedWeight_pos r hr _ _ _ s) ?_⟩
      have hp : 0 < occurrences a (labelledOccurrences T r hr mark q s) := by
        unfold occurrences
        let : BEq (Label T r hr mark q) := instBEqOfDecidableEq
        exact List.count_pos_iff.mpr (List.mem_map.mpr ⟨(a, l.2), hmem, rfl⟩)
      exact_mod_cast hp
  · apply Or.inr
    unfold adjoinedLabels
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩

def actualLabelLaw : Label T r hr mark q → ℚ :=
  occurrenceMix (actualOccurrenceMass T r hr mark q) (adjoinedLabels T r hr mark q)

theorem actualLabelLaw_normalized : ∑ a, actualLabelLaw T r hr mark q a = 1 :=
  occurrenceMix_sum _ _ (adjoinedLabels_nonempty T r hr mark q)
    (actualOccurrence_total_pos T r hr mark q)

theorem actualLabelLaw_pos (a : Label T r hr mark q) : 0 < actualLabelLaw T r hr mark q a :=
  occurrenceMix_pos _ _ (actualOccurrenceMass_nonneg T r hr mark q)
    (actualOccurrence_total_pos T r hr mark q) (mass_pos_or_adjoined T r hr mark q) a

theorem actualLabelLaw_load (a : Label T r hr mark q) :
    actualOccurrenceMass T r hr mark q a ≤ 10 * actualLabelLaw T r hr mark q a :=
  by
    unfold actualLabelLaw
    simpa only [show (2 * 5 : ℚ) = 10 by norm_num] using
      occurrenceMix_load _ (adjoinedLabels T r hr mark q) (actualOccurrenceMass_nonneg T r hr mark q)
        (actualOccurrence_total_pos T r hr mark q) 5 (actualOccurrence_total_le T r hr mark q) a

theorem actualLabelLaw_adjoined (a : Label T r hr mark q)
    (ha : a ∈ adjoinedLabels T r hr mark q) :
    1 / 4 ≤ actualLabelLaw T r hr mark q a := by
  have hc : (0 : ℚ) < 2 * ((adjoinedLabels T r hr mark q).card : ℚ) := by
    have := (adjoinedLabels_nonempty T r hr mark q).card_pos
    positivity
  refine le_trans ?_ (occurrenceMix_adjoined _ _
    (actualOccurrenceMass_nonneg T r hr mark q) a ha)
  have hn : ((adjoinedLabels T r hr mark q).card : ℚ) ≤ 2 := by
    exact_mod_cast adjoinedLabels_card T r hr mark q
  exact one_div_le_one_div_of_le hc (by linarith only [hn])


end
end HaltingLCS.LiteralTests

#print axioms HaltingLCS.LiteralTests.labelledOccurrences_length
#print axioms HaltingLCS.LiteralTests.actualOccurrence_total_le
#print axioms HaltingLCS.LiteralTests.actualOccurrence_total_pos
#print axioms HaltingLCS.LiteralTests.actualLabelLaw_normalized
#print axioms HaltingLCS.LiteralTests.actualLabelLaw_pos
#print axioms HaltingLCS.LiteralTests.actualLabelLaw_load
#print axioms HaltingLCS.LiteralTests.actualLabelLaw_adjoined
