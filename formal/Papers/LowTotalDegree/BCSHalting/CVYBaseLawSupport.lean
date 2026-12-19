module

public import Papers.LowTotalDegree.BCSHalting.CVYBaseRelatorLaw
import Mathlib.Tactic

/-! Positive support and fixed-square properties of the cleaned actual
base relator distribution. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYBase

open Finset CVY CVYFullWordWalk

variable {k : ℕ}

theorem squareWord_notFreeTrivial (v : Binary k) (hv : v ≠ 0) :
    freeRelator (squareWord v) ≠ 1 := by
  intro h
  let f : Binary k → Multiplicative ℤ := fun _ => Multiplicative.ofAdd (1 : ℤ)
  have hm := congrArg (FreeGroup.lift f) h
  rw [freeRelator_eval, map_one] at hm
  simp only [squareWord, vectorLetter, ite_eq_right hv, eval] at hm
  change (1 : ℤ) + 1 = 0 at hm
  omega

theorem shortFixed_notFreeTrivial (hk : 0 < k) :
    freeRelator (shortList (shortFixed hk)) ≠ 1 := by
  rw [shortFixed, shortList_shortWord]
  exact squareWord_notFreeTrivial _ (standard_ne_zero _)

theorem transferTrivial_notFreeTrivial (hk : 0 < k) (r : ShortWord k) :
    freeRelator (shortList (transferTrivial hk r)) ≠ 1 := by
  unfold transferTrivial
  split
  · exact shortFixed_notFreeTrivial hk
  · assumption

theorem bitUniform_support_all {A : Type} [Fintype A] [Nonempty A] (a : A) :
    a ∈ (bitUniform A).support := by
  rw [PMF.mem_support_iff, bitUniform_apply]
  simp

theorem uniformShortOr_of_mem (s : Finset (ShortWord k)) (f : ShortWord k) (r : ShortWord k)
    (hr : r ∈ s) : r ∈ (uniformShortOr s f).support := by
  have h : s.Nonempty := ⟨r, hr⟩
  let _ : Nonempty ↑s := ⟨⟨r, hr⟩⟩
  rw [uniformShortOr, dite_eq_left h]
  exact (PMF.mem_support_map_iff _ _ _).mpr ⟨⟨r, hr⟩, bitUniform_support_all _, rfl⟩

theorem rawFourLaw_support_allRelators (hk : 0 < k) (J : ℕ) (initial : Finset (Binary k))
    (p : PMF (ShortWord k)) (allRelators : Finset (ShortWord k)) (r : ShortWord k)
    (hr : r ∈ allRelators) : r ∈ (rawFourLaw hk J initial p allRelators).support := by
  unfold rawFourLaw
  apply (PMF.mem_support_bind_iff _ _ _).mpr
  refine ⟨3, bitUniform_support_all _, ?_⟩
  have h₀ : (3 : Fin 4) ≠ 0 := by decide
  have h₁ : (3 : Fin 4) ≠ 1 := by decide
  have h₂ : (3 : Fin 4) ≠ 2 := by decide
  simpa only [ite_eq_right h₀, ite_eq_right h₁, ite_eq_right h₂] using
    uniformShortOr_of_mem allRelators (shortFixed hk) r hr

theorem finalFourLaw_support_all_nontrivial (hk : 0 < k) (J : ℕ) (initial : Finset (Binary k))
    (p : PMF (ShortWord k)) (allRelators : Finset (ShortWord k)) (r : ShortWord k)
    (hr : r ∈ allRelators) (hn : freeRelator (shortList r) ≠ 1) :
    r ∈ (finalFourLaw hk J initial p allRelators).support := by
  unfold finalFourLaw
  exact (PMF.mem_support_map_iff _ _ _).mpr
    ⟨r, rawFourLaw_support_allRelators hk J initial p allRelators r hr, ite_eq_right hn⟩

section BasicConcreteSupport

variable (k : ℕ) [Fintype (BitField 3200 k)] [DecidableEq (BitField 3200 k)]

/-- No freely trivial written word survives the specified transfer. -/
theorem concreteBaseLaw_no_free_trivial (hk : 0 < k) (J : ℕ) (r : ShortWord k)
    (hr : r ∈ (concreteBaseLaw k hk J).support) : freeRelator (shortList r) ≠ 1 := by
  unfold concreteBaseLaw finalFourLaw at hr
  obtain ⟨w, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
  exact transferTrivial_notFreeTrivial hk w

theorem concreteBaseLaw_nonempty_word (hk : 0 < k) (J : ℕ) (r : ShortWord k)
    (hr : r ∈ (concreteBaseLaw k hk J).support) : shortList r ≠ [] := by
  intro hr₀
  have h := concreteBaseLaw_no_free_trivial k hk J r hr
  rw [hr₀] at h
  exact h rfl

theorem concreteBaseLaw_positive_weight (hk : 0 < k) (J : ℕ) (r : ShortWord k)
    (hr : r ∈ (concreteBaseLaw k hk J).support) :
    0 < (concreteBaseLaw k hk J r).toReal :=
  ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hr) ((concreteBaseLaw k hk J).apply_ne_top r)

/-- Every exact positive-letter square of the actual generator set
occurs with positive weight after the cleaning operation. -/
theorem concreteBaseLaw_square (hk : 0 < k) (J : ℕ) (v : Binary k)
    (hv : v ∈ baseGenerators (concreteInitialVectors k) J) :
    shortWord (squareWord v) ((squareWord_length _).trans (by decide)) ∈
      (concreteBaseLaw k hk J).support := by
  have hne : v ≠ 0 :=
    fun he => (zero_not_mem_base (concreteInitialVectors k) J) (he ▸ hv)
  have hr : squareWord v ∈ relationSet (concreteInitialVectors k) J (concreteParitySet k hk) :=
    mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨v, hv, rfl⟩))
  unfold concreteBaseLaw
  apply finalFourLaw_support_all_nontrivial
  · exact mem_image.mpr ⟨⟨squareWord v, hr⟩, mem_attach _ _, rfl⟩
  · rw [shortList_shortWord]
    exact squareWord_notFreeTrivial v hne

end BasicConcreteSupport

section CleanedSupport


theorem shortList_injective : Function.Injective (shortList (k := k)) := by
  rintro ⟨r, f⟩ ⟨s, g⟩ h
  have he : r = s := Fin.ext (by
    simpa only [shortList, List.length_ofFn] using congrArg List.length h)
  subst s
  have hf : f = g := List.ofFn_injective h
  subst g
  rfl

theorem uniformShortOr_cases (s : Finset (ShortWord k)) (f r : ShortWord k)
    (hr : r ∈ (uniformShortOr s f).support) : r ∈ s ∨ r = f := by
  by_cases h : s.Nonempty
  · rw [uniformShortOr, dite_eq_left h] at hr
    obtain ⟨x, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
    exact Or.inl x.property
  · rw [uniformShortOr, dite_eq_right h, PMF.support_pure] at hr
    exact Or.inr (Set.mem_singleton_iff.mp hr)

theorem splitWordLaw_cases (hk : 0 < k) (J : ℕ) (r : ShortWord k)
    (hr : r ∈ (splitWordLaw hk J).support) :
    shortList r ∈ (Icc 2 (min J k)).biUnion splitRelators ∨ r = shortFixed hk := by
  by_cases h : (Icc 2 (min J k)).Nonempty
  · rw [splitWordLaw, dite_eq_left h] at hr
    obtain ⟨j, _, hj⟩ := (PMF.mem_support_bind_iff _ _ _).mp hr
    obtain ⟨x, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hj
    rw [shortList_shortWord]
    exact Or.inl (mem_biUnion.mpr ⟨j.val, j.property, mem_biUnion.mpr
      ⟨x.1.val, mem_filter.mpr ⟨mem_univ _, x.1.property⟩,
        mem_image.mpr ⟨x.2.val, x.2.property, rfl⟩⟩⟩)
  · rw [splitWordLaw, dite_eq_right h, PMF.support_pure] at hr
    exact Or.inr (Set.mem_singleton_iff.mp hr)

section ConcreteSupport

variable (k : ℕ) [Fintype (BitField 3200 k)] [DecidableEq (BitField 3200 k)]

abbrev concreteRawWords (hk : 0 < k) (J : ℕ) : Finset (BaseWord k) :=
  relationSet (concreteInitialVectors k) J (concreteParitySet k hk)

theorem fixed_mem_concreteRawWords (hk : 0 < k) (J : ℕ) (hJ : 1 ≤ J) :
    shortList (shortFixed hk) ∈ concreteRawWords k hk J := by
  rw [shortFixed, shortList_shortWord]
  exact mem_union_left _ (mem_union_right _ (mem_image.mpr
    ⟨standard ⟨0, hk⟩, standard_mem_base _ hJ _, rfl⟩))

theorem mem_concreteRawRelatorSet_iff (hk : 0 < k) (J : ℕ) (r : ShortWord k) :
    r ∈ concreteRawRelatorSet k hk J ↔ shortList r ∈ concreteRawWords k hk J := by
  constructor
  · intro hr
    obtain ⟨w, _, rfl⟩ := mem_image.mp hr
    simpa only [shortList_shortWord] using w.property
  · intro hr
    refine mem_image.mpr ⟨⟨shortList r, hr⟩, mem_attach _ _, ?_⟩
    apply shortList_injective
    exact shortList_shortWord _ _

theorem concreteRawLaw_support_used (hk : 0 < k) (J : ℕ) (hJ : 1 ≤ J) (r : ShortWord k)
    (hr : r ∈ (rawFourLaw hk J (concreteInitialVectors k) (parityWordLaw k hk)
      (concreteRawRelatorSet k hk J)).support) : shortList r ∈ concreteRawWords k hk J := by
  classical
  unfold rawFourLaw at hr
  obtain ⟨i, _, hi⟩ := (PMF.mem_support_bind_iff _ _ _).mp hr
  have hcase : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hcase with h | h | h | h <;> subst i
  · have hr' : r ∈ (parityWordLaw k hk).support := by simpa only [↓reduceIte] using hi
    have hp : shortList r ∈ concreteParitySet k hk :=
      mem_image.mpr ⟨r, mem_filter.mpr ⟨mem_univ _, hr'⟩, rfl⟩
    exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ hp)))
  · have h₀ : (1 : Fin 4) ≠ 0 := by decide
    have hr' : r ∈ (uniformShortOr (shortPrefixSet (concreteInitialVectors k))
        (shortFixed hk)).support := by
      simpa only [ite_eq_right h₀, ↓reduceIte] using hi
    rcases uniformShortOr_cases _ _ _ hr' with hr' | rfl
    · obtain ⟨x, _, rfl⟩ := mem_image.mp hr'
      rw [shortList_shortWord]
      exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ x.property)))
    · exact fixed_mem_concreteRawWords k hk J hJ
  · have h₀ : (2 : Fin 4) ≠ 0 := by decide
    have h₁ : (2 : Fin 4) ≠ 1 := by decide
    have hr' : r ∈ (splitWordLaw hk J).support := by
      simpa only [ite_eq_right h₀, ite_eq_right h₁, ↓reduceIte] using hi
    rcases splitWordLaw_cases hk J r hr' with hr' | rfl
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hr'))
    · exact fixed_mem_concreteRawWords k hk J hJ
  · have h₀ : (3 : Fin 4) ≠ 0 := by decide
    have h₁ : (3 : Fin 4) ≠ 1 := by decide
    have h₂ : (3 : Fin 4) ≠ 2 := by decide
    have hr' : r ∈ (uniformShortOr (concreteRawRelatorSet k hk J) (shortFixed hk)).support := by
      simpa only [ite_eq_right h₀, ite_eq_right h₁, ite_eq_right h₂] using hi
    rcases uniformShortOr_cases _ _ _ hr' with hr' | rfl
    · exact (mem_concreteRawRelatorSet_iff k hk J r).mp hr'
    · exact fixed_mem_concreteRawWords k hk J hJ

/-- Cleaning removes exactly the freely trivial raw relators. No probabilistic
branch introduces a word outside the original finite relation set. -/
theorem concreteBaseLaw_support_iff (hk : 0 < k) (J : ℕ) (hJ : 1 ≤ J) (r : ShortWord k) :
    r ∈ (concreteBaseLaw k hk J).support ↔
      shortList r ∈ concreteRawWords k hk J ∧ freeRelator (shortList r) ≠ 1 := by
  constructor
  · intro hr
    refine ⟨?_, concreteBaseLaw_no_free_trivial k hk J r hr⟩
    unfold concreteBaseLaw finalFourLaw at hr
    obtain ⟨s, hs, he⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
    by_cases ht : freeRelator (shortList s) = 1
    · rw [transferTrivial, ite_eq_left ht] at he
      rw [← he]
      exact fixed_mem_concreteRawWords k hk J hJ
    · rw [transferTrivial, ite_eq_right ht] at he
      rw [← he]
      exact concreteRawLaw_support_used k hk J hJ s hs
  · rintro ⟨hr, hn⟩
    exact finalFourLaw_support_all_nontrivial hk J _ _ _
      r ((mem_concreteRawRelatorSet_iff k hk J r).mpr hr) hn

end ConcreteSupport

end CleanedSupport

end Papers.LowTotalDegree.BCSHalting.CVYBase
