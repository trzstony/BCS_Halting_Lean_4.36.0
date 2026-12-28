import NativeQuadraticRegistryCompiler
import NativeQuadraticEmissionWeights

set_option maxHeartbeats 570000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency true
set_option linter.unusedSimpArgs false

/-! Every actual emitted root registry law is a positive rational law with
mass one. A checked self-commutator supplies nonzero occurrence mass at
each allowed root, and the degree-four unit is always adjoined. -/

namespace HaltingLCS.NativeQuadraticRegistry

open Papers.LowTotalDegree.BCSHalting HaltingLCSExtendTable
open HaltingLCS.NativeQuadraticFiveEmission
open HaltingLCS.NativeLiteralFiveEmission (Pair Letter WireWord WeightedWord Layout root literalComm commProto mem_fixedList manuscriptLayout manuscriptRank manuscriptRank_gt layout markerPair)
open HaltingLCS.NativeRootRegistry (Input PairLabels Registry allPairs pairCode mem_allPairs countAt_eq_signed occurrencesOf_exact countAt rawRows occurrencesOf_self_comm signedAt signedAt_length distinct_nodup)
open HaltingLCS.NativeRootMassArithmetic
open HaltingLCS.NativeBasisParametricFive (indexWire)
open HaltingLCS.NativeCoefficientRows (Row)
open HaltingLCS.LiteralTests (Root Compat Chain TablePattern)
open scoped BigOperators

attribute [local irreducible] unsignedNumerator signedMass literalBranches labelWeights
  integerLabels literalRegistry fromDense prepared manuscriptLayout

set_option linter.style.haveILetI false in
private theorem actual_branch_lengths (p : DenseInput) :
    let L := manuscriptLayout
    let q := prepared p
    0 < (relBranch q).length ∧ 0 < (tableBranch L q).length ∧
      0 < (commBranch L q).length ∧ 0 < (mulBranch L q).length ∧ 0 < (permBranch L q).length := by
  have hpc := patternCounts manuscriptRank manuscriptRank_gt
  have hl : manuscriptLayout = layout manuscriptRank manuscriptRank_gt := by
    unfold manuscriptLayout
    rfl

  rw [← hl] at hpc
  have hbc := branchCounts manuscriptLayout (prepared p)
  dsimp only
  refine ⟨hbc.1.symm ▸ prepared_rels_pos p, ?_, ?_, ?_, ?_⟩
  · rw [hbc.2.1, hpc.1]
    exact Fintype.card_pos
  · rw [hbc.2.2.1, hpc.2.1]
    exact Nat.mul_pos Fintype.card_pos (pow_pos (prepared_second_pos p) _)
  · rw [hbc.2.2.2.1, hpc.2.2.1]
    exact Nat.mul_pos Fintype.card_pos (pow_pos (prepared_first_pos p) _)
  · rw [hbc.2.2.2.2, hpc.2.2.2]
    haveI : Nonempty (Permutations manuscriptRank) := ⟨Equiv.refl _⟩
    exact Nat.mul_pos Fintype.card_pos (prepared_first_pos p)

private theorem sum_pos_of_mem {l : List ℚ} (h : ∀ a ∈ l, 0 ≤ a)
    {v : ℚ} (hv : v ∈ l) (hp : 0 < v) : 0 < l.sum := by
  induction l with
  | nil => simp at hv
  | cons a l ih =>
    rw [List.sum_cons]
    have hl : ∀ x ∈ l, 0 ≤ x := fun x hx => h x (List.mem_cons_of_mem _ hx)
    rcases List.mem_cons.mp hv with h' | h'
    · exact add_pos_of_pos_of_nonneg (h' ▸ hp) (List.sum_nonneg hl)
    · exact add_pos_of_nonneg_of_pos (h _ (List.mem_cons_self ..)) (ih hl h')

private theorem signedMass_actual (p : DenseInput) (a : Letter) :
    value (signedMass (literalBranches p,a)) =
      ((fromDense p).map (fun w => rationalWeight w * (w.1.count a : ℚ))).sum := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := actual_branch_lengths p
  have hL₁ : 0 < (literalBranches p).1.length := by simpa only [literalBranches] using h₁
  have hL₂ : 0 < (literalBranches p).2.1.length := by simpa only [literalBranches] using h₂
  have hL₃ : 0 < (literalBranches p).2.2.1.length := by simpa only [literalBranches] using h₃
  have hL₄ : 0 < (literalBranches p).2.2.2.1.length := by simpa only [literalBranches] using h₄
  have hL₅ : 0 < (literalBranches p).2.2.2.2.length := by simpa only [literalBranches] using h₅
  rw [signedMass, fiveSum_exact _ (branchFraction_pos hL₁) (branchFraction_pos hL₂)
    (branchFraction_pos hL₃) (branchFraction_pos hL₄) (branchFraction_pos hL₅)]
  simp only [branchFractions, literalBranches, branchFraction_exact, fromDense, emitFive,
    List.map_append,List.sum_append]
  rfl


private theorem signedMass_nonneg (p : DenseInput) (a : Letter) :
    0 ≤ value (signedMass (literalBranches p,a)) := by
  rw [signedMass_actual]
  apply List.sum_nonneg
  intro x hx
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
  exact mul_nonneg (fromDense_positive p t ht).le (by positivity)

private theorem signedMass_pos (p : DenseInput) (a : Letter)
    {t : WeightedWord} (ht : t ∈ fromDense p) (hc : 0 < t.1.count a) :
    0 < value (signedMass (literalBranches p,a)) := by
  rw [signedMass_actual]
  have hh (x : ℚ) (hx : x ∈ (fromDense p).map (fun w => rationalWeight w * (w.1.count a : ℚ))) :
      0 ≤ x := by
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    exact mul_nonneg (fromDense_positive p w hw).le (by positivity)
  exact sum_pos_of_mem hh (List.mem_map_of_mem ht)
    (mul_pos (fromDense_positive p t ht) (by exact_mod_cast hc))

private theorem used_numerator_pos (p : DenseInput) (q : Pair) (a : Row)
    {t : WeightedWord} (ht : t ∈ fromDense p) (hc : 0 < countAt q a t.1) :
    0 < unsignedNumerator (literalBranches p,q,a) := by
  rw [countAt_eq_signed, occurrencesOf_exact] at hc
  have hp : 0 < value (unsignedNumerator (literalBranches p,q,a), sharedDenominator (literalBranches p)) := by
    rw [unsignedNumerator_exact]
    by_cases hz : 0 < t.1.count (root q a false)
    · exact add_pos_of_pos_of_nonneg (signedMass_pos p _ ht hz) (signedMass_nonneg p _)
    · have hs : 0 < t.1.count (root q a true) := by omega
      exact add_pos_of_nonneg_of_pos (signedMass_nonneg p _) (signedMass_pos p _ ht hs)
  by_contra! hn
  have he : unsignedNumerator (literalBranches p,q,a) = 0 := by omega
  have hzero : value (unsignedNumerator (literalBranches p,q,a),
      sharedDenominator (literalBranches p)) = 0 := by
    rw [he]
    exact zero_div _
  rw [hzero] at hp
  exact (lt_irrefl _) hp

private theorem everyPair_used (p : DenseInput) (q : Root manuscriptRank manuscriptRank_gt) :
    ∃ a, ∃ t ∈ fromDense p, 0 < countAt (pairCode q) a t.1 := by
  let P : Compat manuscriptRank manuscriptRank_gt := ⟨⟨q,q⟩, q.property.1.symm, q.property.1⟩
  let Q := prepared p
  obtain ⟨a,ha⟩ := List.length_pos_iff_exists_mem.mp (prepared_second_pos p)
  let w := literalComm (pairCode q,pairCode q) a a
  have hw : w ∈ commBranch manuscriptLayout Q := by
    apply List.mem_flatMap.mpr
    refine ⟨commProto P, ?_, ?_⟩
    · unfold manuscriptLayout layout
      exact List.mem_map_of_mem (mem_fixedList P)
    · refine List.mem_map.mpr ⟨(a,a), ?_, rfl⟩
      exact List.pair_mem_product.mpr ⟨ha,ha⟩
  let t := (w,1,5*(commBranch manuscriptLayout Q).length)
  refine ⟨a,t,?_,?_⟩
  · have ht : t ∈ weighted (commBranch manuscriptLayout Q) := (weighted_support _ _).mpr
      ⟨w,hw,rfl⟩
    simp only [fromDense, emitFive, List.mem_append]
    exact Or.inl (Or.inl (Or.inr ht))
  · rw [countAt_eq_signed, occurrencesOf_self_comm]
    decide

private theorem unit_adjoined (p : RegistryCompilerInput) (q : Pair) :
    (one4 p.1.1,true) ∈ labels q markerPair (p.1.1,p.2,fromDense p.1) := by
  apply mem_labels.mpr
  constructor
  · exact mem_labelRows.mpr (Or.inr (Or.inl rfl))
  · simp [adjoinedFlag]

private theorem actual_label_totals (p : RegistryCompilerInput) (q : Pair)
    (hq : q ∈ allPairs manuscriptRank manuscriptRank_gt) :
    let L := integerLabels (literalBranches p.1, q, labels q markerPair (p.1.1,p.2,fromDense p.1))
    0 < total L ∧ 0 < adjoinedCount L := by
  dsimp only
  constructor
  · obtain ⟨Q,rfl⟩ := mem_allPairs.mp hq
    obtain ⟨a,t,ht,ha⟩ := everyPair_used p.1 Q
    let b := adjoinedFlag (pairCode Q) markerPair (p.1.1,p.2,fromDense p.1) a
    have hm : (a,b) ∈ labels (pairCode Q) markerPair (p.1.1,p.2,fromDense p.1) :=
      mem_labels.mpr ⟨mem_labelRows.mpr (Or.inl ⟨t,ht,ha⟩),rfl⟩
    let z : CountRecord := (a,unsignedNumerator (literalBranches p.1,pairCode Q,a),b)
    have hz : z ∈ integerLabels
        (literalBranches p.1,pairCode Q,labels (pairCode Q) markerPair (p.1.1,p.2,fromDense p.1)) := by
      rw [integerLabels]
      exact List.mem_map.mpr ⟨(a,b),hm,rfl⟩
    apply List.sum_pos_iff_exists_pos_nat.mpr
    exact ⟨z.2.1, List.mem_map.mpr ⟨z,hz,rfl⟩, used_numerator_pos p.1 _ a ht ha⟩
  · apply List.countP_pos_iff.mpr
    let z : CountRecord := (one4 p.1.1,unsignedNumerator (literalBranches p.1,q,one4 p.1.1),true)
    refine ⟨z, ?_, rfl⟩
    rw [integerLabels]
    exact List.mem_map.mpr ⟨(one4 p.1.1,true),unit_adjoined p q,rfl⟩

theorem literalRootLaws_normalized (p : RegistryCompilerInput) (a : RootLaw)
    (ha : a ∈ literalRootLaws p) :
    (a.2.map (value ∘ Prod.snd)).sum = 1 := by
  unfold literalRootLaws at ha
  obtain ⟨⟨q,rows⟩,hmem,rfl⟩ := List.mem_map.mp ha
  have hmem' : (q,rows) ∈ registryFor (allPairs manuscriptRank manuscriptRank_gt) markerPair
      (p.1.1,p.2,fromDense p.1) := by simpa only [literalRegistry] using hmem
  obtain ⟨hq,rfl⟩ := mem_registryFor.mp hmem'
  have ht := actual_label_totals p q hq
  exact labelWeights_normalized _ ht.1 ht.2

theorem literalRootLaws_positive (p : RegistryCompilerInput) (a : RootLaw)
    (ha : a ∈ literalRootLaws p) (z : LabelRecord) (hz : z ∈ a.2) : 0 < value z.2 := by
  unfold literalRootLaws at ha
  obtain ⟨⟨q,rows⟩,hmem,rfl⟩ := List.mem_map.mp ha
  have hmem' : (q,rows) ∈ registryFor (allPairs manuscriptRank manuscriptRank_gt) markerPair
      (p.1.1,p.2,fromDense p.1) := by simpa only [literalRegistry] using hmem
  obtain ⟨hq,rfl⟩ := mem_registryFor.mp hmem'
  have ht := actual_label_totals p q hq
  unfold labelWeights NativeRootMassArithmetic.normalize at hz
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
  rw [integerLabels] at hy
  obtain ⟨⟨row,b⟩,hb,rfl⟩ := List.mem_map.mp hy
  apply normalize_positive _ _ ht.1 ht.2
  obtain ⟨hrow,hflag⟩ := mem_labels.mp hb
  rcases mem_labelRows.mp hrow with ⟨t,ht,hused⟩ | hAdjoin
  · exact Or.inl (used_numerator_pos p.1 q row ht hused)
  · exact Or.inr (hflag.trans (by simp only [adjoinedFlag, decide_eq_true_eq]; exact hAdjoin))

/-- Each signed occurrence can contribute to at most one distinct label. -/
theorem countAt_sum_le (q : Pair) (rows : List Row) (h : rows.Nodup) (w : WireWord) :
    (rows.map fun a => countAt q a w).sum ≤ w.length := by
  classical
  let u := (signedAt q w).map Prod.fst
  have hc (a : Row) : u.count a = countAt q a w := by
    simp only [u,countAt,List.count_eq_countP,List.countP_map,Function.comp_def]
    apply congrArg (fun test : Row × Bool → Bool => (signedAt q w).countP test)
    funext x
    exact Bool.eq_iff_iff.mpr (by simp)
  simp_rw [← hc]
  rw [← List.sum_toFinset _ h]
  calc
    _ ≤ ∑ a ∈ rows.toFinset ∪ u.toFinset, u.count a :=
      Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = ∑ a ∈ u.toFinset, u.count a := by
      symm
      apply Finset.sum_subset Finset.subset_union_right
      intro a _ ha
      exact List.count_eq_zero.mpr (fun hm => ha (List.mem_toFinset.mpr hm))
    _ = u.length := by
      calc
        _ = ∑ a ∈ u.toFinset, @List.count Row instBEqOfDecidableEq a u := by
          apply Finset.sum_congr rfl
          intro a _
          simp only [List.count_eq_countP]
          apply congrArg (fun test : Row → Bool => u.countP test)
          funext x
          exact Bool.eq_iff_iff.mpr (by simp)
        _ = u.length := List.sum_toFinset_count_eq_length u
    _ ≤ w.length := by simpa only [u,List.length_map] using signedAt_length q w

theorem unsignedValue_actual (p : DenseInput) (q : Pair) (a : Row) :
    value (unsignedNumerator (literalBranches p,q,a),sharedDenominator (literalBranches p)) =
      ((fromDense p).map (fun w => rationalWeight w * (countAt q a w.1 : ℚ))).sum := by
  rw [unsignedNumerator_exact,signedMass_actual,signedMass_actual,← List.sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro w _
  rw [countAt_eq_signed,occurrencesOf_exact,Nat.cast_add,mul_add]

private theorem list_sum_switch {A B : Type} (is : List A) (js : List B) (f : A → B → ℚ) :
    (is.map fun i => (js.map (f i)).sum).sum =
      (js.map fun j => (is.map fun i => f i j).sum).sum := by
  induction is with
  | nil => simp
  | cons a is ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih, List.sum_map_add]

private theorem list_sum_mono {A : Type} (l : List A) (f g : A → ℚ)
    (h : ∀ a ∈ l, f a ≤ g a) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (h _ (List.mem_cons_self ..))
      (ih (fun b hb => h _ (List.mem_cons_of_mem _ hb)))

private theorem actualDenominator_pos (p : DenseInput) :
    0 < sharedDenominator (literalBranches p) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := actual_branch_lengths p
  simp only [sharedDenominator,signedMass,fiveSum,add,branchFractions,branchFraction,literalBranches,branches]
  positivity

theorem allLabelsWeight_readout (p : RegistryCompilerInput) (q : Pair)
    (hq : q ∈ allPairs manuscriptRank manuscriptRank_gt)
    (j : Fin (labelRows q markerPair (p.1.1,p.2,fromDense p.1)).length) :
    let rows := labelRows q markerPair (p.1.1,p.2,fromDense p.1)
    let a := rows.get j
    let z := (a,adjoinedFlag q markerPair (p.1.1,p.2,fromDense p.1) a)
    let L := integerLabels (literalBranches p.1,q,labels q markerPair (p.1.1,p.2,fromDense p.1))
    let k := (a,unsignedNumerator (literalBranches p.1,q,a),z.2)
    let w := value (mix (k.2.1,total L,adjoinedCount L,k.2.2))
    (((fromDense p.1).map fun t => rationalWeight t * (countAt q a t.1 : ℚ)).sum ≤ 10*w) ∧
      (z.2 = true → (1/4 : ℚ) ≤ w) := by
  dsimp only
  let R := (p.1.1,p.2,fromDense p.1)
  let rows := labelRows q markerPair R
  let L := integerLabels (literalBranches p.1,q,labels q markerPair R)
  let a := rows.get j
  let z : CountRecord := (a,unsignedNumerator (literalBranches p.1,q,a),adjoinedFlag q markerPair R a)
  let den := sharedDenominator (literalBranches p.1)
  have hden : 0 < den := actualDenominator_pos p.1
  obtain ⟨hT,hA⟩ := actual_label_totals p q hq
  have hTotal : (total L : ℚ) / den ≤ 5 := by
    have hrows : rows.Nodup := distinct_nodup _
    have hEq : (total L : ℚ) / den =
        (rows.map fun a => value (unsignedNumerator (literalBranches p.1,q,a),den)).sum := by
      unfold L total
      simp only [integerLabels,labels,List.map_map,Function.comp_def,Nat.cast_list_sum,value]
      simp only [div_eq_mul_inv,List.sum_map_mul_right]
      rfl
    rw [hEq]
    simp only [den,unsignedValue_actual]
    rw [list_sum_switch]
    simp only [List.sum_map_mul_left]
    calc
      _ ≤ ((fromDense p.1).map fun t => rationalWeight t * 5).sum := by
        apply list_sum_mono
        intro t ht
        apply mul_le_mul_of_nonneg_left _ (fromDense_positive p.1 _ ht).le
        have hx := (countAt_sum_le q rows hrows t.1).trans (fromDense_word_length p.1 t ht)
        have hxq : (((rows.map fun a => countAt q a t.1).sum : ℕ) : ℚ) ≤ 5 := by
          exact_mod_cast hx
        simpa only [Nat.cast_list_sum,List.map_map,Function.comp_def] using hxq
      _ = 5 := by
        rw [List.sum_map_mul_right,fromDense_law_total,one_mul]
  have hA₂ : adjoinedCount L ≤ 2 := by
    have hEq : adjoinedCount L = (rows.filter (adjoinedFlag q markerPair R)).length := by
      simp only [L,adjoinedCount,integerLabels,labels,List.countP_map,Function.comp_def]
      exact List.countP_eq_length_filter
    rw [hEq]
    have hsub : rows.filter (adjoinedFlag q markerPair R) ⊆ adjoined q markerPair R := by
      intro x hx
      exact mem_adjoined.mpr (List.mem_filter.mp hx).2
    have hn : (rows.filter (adjoinedFlag q markerPair R)).Nodup :=
      (distinct_nodup _).filter _
    exact (hn.length_le_of_subset hsub).trans (by
      by_cases h : q = markerPair <;> simp [adjoined,h])
  constructor
  · rw [← unsignedValue_actual]
    change (z.2.1 : ℚ) / den ≤ 10 * value (mix (z.2.1,total L,adjoinedCount L,z.2.2))
    exact normalize_load L z den hden hT hA hTotal
  · exact normalize_adjoined_charge L z hT hA hA₂

end HaltingLCS.NativeQuadraticRegistry

#print axioms HaltingLCS.NativeQuadraticRegistry.literalRootLaws_normalized
#print axioms HaltingLCS.NativeQuadraticRegistry.literalRootLaws_positive

#print axioms HaltingLCS.NativeQuadraticRegistry.allLabelsWeight_readout
