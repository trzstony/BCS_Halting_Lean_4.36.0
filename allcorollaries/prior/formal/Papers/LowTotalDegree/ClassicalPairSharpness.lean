module

public import Papers.LowTotalDegree.ExtendedBlockPreparation
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic

/-! Exact example in main.tex, Corollary ldt:cor:R. The uniform unordered
pair test on a singleton zero code has best classical decoding factor
choose(n,2) when exactly one pair forbids the all-ones local answer. -/

@[expose] public section
namespace Papers.LowTotalDegree.ClassicalPairSharpness

open Finset
open scoped BigOperators

variable {X : Type} [Fintype X] [DecidableEq X]

local notation "n₀" => Fintype.card X
local notation "N₀" => Nat.choose (Fintype.card X) 2

def pairBlocks (X : Type) [Fintype X] [DecidableEq X] : Finset (Finset X) :=
  powersetCard 2 univ

@[simp]
theorem mem_pairBlocks {S : Finset X} : S ∈ pairBlocks X ↔ S.card = 2 := by
  simp [pairBlocks]

theorem card_pairBlocks : (pairBlocks X).card = N₀ := by
  simp [pairBlocks, card_powersetCard]

noncomputable def pairLaw (S : Finset X) : ℝ :=
  if S ∈ pairBlocks X then 1 / (N₀ : ℝ) else 0

omit [DecidableEq X] in
theorem pairNumber_pos (hn : 2 ≤ n₀) : (0 : ℝ) < N₀ := by
  exact_mod_cast Nat.choose_pos hn

theorem pairLaw_nonneg (S : Finset X) : 0 ≤ pairLaw S := by
  unfold pairLaw
  split <;> positivity

theorem pairLaw_sum (hn : 2 ≤ n₀) : ∑ S : Finset X, pairLaw S = 1 := by
  have hs : (∑ S ∈ pairBlocks X, pairLaw S) = ∑ S : Finset X, pairLaw S := by
    refine sum_subset (subset_univ _) ?_
    intro S _ hS
    exact ite_eq_right hS
  have hc : (∑ S ∈ pairBlocks X, pairLaw S) = ∑ _S ∈ pairBlocks X, (1 / (N₀ : ℝ)) :=
    sum_congr rfl fun _ hS => ite_eq_left hS
  rw [← hs, hc, sum_const, card_pairBlocks, nsmul_eq_mul, one_div,
    mul_inv_cancel₀ (pairNumber_pos hn).ne']

theorem pair_eq_of_mem {a b : X} {S : Finset X} (hab : a ≠ b)
    (hS : S ∈ pairBlocks X) (ha : a ∈ S) (hb : b ∈ S) : S = {a, b} := by
  apply (eq_of_subset_of_card_le ?_ ?_).symm
  · exact insert_subset ha (singleton_subset_iff.mpr hb)
  · rw [mem_pairBlocks.mp hS, card_pair hab]

theorem pairLaw_isPairLaw (hn : 2 ≤ n₀) : IsPairLaw (pairLaw (X := X)) := by
  refine ⟨hn, pairLaw_nonneg, pairLaw_sum hn, ?_, ?_⟩
  · intro S hS
    by_contra! ht
    exact hS (ite_eq_right fun h => by have := mem_pairBlocks.mp h; omega)
  · intro a b hab
    unfold pairProb
    rw [sum_eq_single ({a, b} : Finset X)]
    · have hp : ({a, b} : Finset X) ∈ pairBlocks X := mem_pairBlocks.mpr (card_pair hab)
      have hm : a ∈ ({a, b} : Finset X) ∧ b ∈ ({a, b} : Finset X) :=
        ⟨mem_insert_self _ _, mem_insert_of_mem (mem_singleton_self _)⟩
      rw [pairLaw, ite_eq_left hp, ite_eq_left hm, mul_one, card_pair hab, Nat.cast_ofNat,
        Nat.cast_choose_two]
      have hnR : (2 : ℝ) ≤ n₀ := by exact_mod_cast hn
      field_simp [show (n₀ : ℝ) ≠ 0 by linarith, show (n₀ : ℝ) - 1 ≠ 0 by linarith]
      ring
    · intro S _ hne
      by_cases hS : S ∈ pairBlocks X
      · have hnot : ¬(a ∈ S ∧ b ∈ S) := fun h => hne (pair_eq_of_mem hab hS h.1 h.2)
        simp [hnot]
      · simp [pairLaw, hS]
    · exact fun h => (h (mem_univ _)).elim

/-- The only global codeword is the all-zero word. -/
def zeroCode (X : Type) : Finset (X → Bool) := {fun _ => false}

/-- Both constants are allowed away from the distinguished pair; the
distinguished pair permits only the zero word. -/
def localAllowed (marked S : Finset X) (g : X → Bool) : Prop :=
  (∀ x ∈ S, g x = false) ∨ (S ≠ marked ∧ ∀ x ∈ S, g x = true)

omit [Fintype X] [DecidableEq X] in
theorem localAllowed_constant {marked S : Finset X} {g : X → Bool}
    (h : localAllowed marked S g) : ∃ b : Bool, ∀ x ∈ S, g x = b :=
  h.elim (fun h₀ => ⟨false, h₀⟩) (fun h₁ => ⟨true, h₁.2⟩)

omit [Fintype X] [DecidableEq X] in
theorem localAllowed_agreement_zero {marked S : Finset X} {g g' : X → Bool}
    (hg : localAllowed marked S g) (hg' : localAllowed marked S g')
    (hd : ∃ x ∈ S, g x ≠ g' x) : (S.filter fun x => g x = g' x).card = 0 := by
  obtain ⟨u, hu⟩ := localAllowed_constant hg
  obtain ⟨v, hv⟩ := localAllowed_constant hg'
  obtain ⟨x, hx, hn⟩ := hd
  have huv : u ≠ v := fun he => hn ((hu x hx).trans (he.trans (hv x hx).symm))
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨hy, he⟩ := mem_filter.mp hy
  exact huv ((hu y hy).symm.trans (he.trans (hv y hy)))

def falsePoints (f : X → Bool) : Finset X := univ.filter fun x => f x = false
def truePoints (f : X → Bool) : Finset X := univ.filter fun x => f x = true

def crossingPairs (f : X → Bool) : Finset (Finset X) :=
  ((falsePoints f) ×ˢ (truePoints f)).image fun p => {p.1, p.2}

theorem crossingPairs_card (f : X → Bool) :
    (crossingPairs f).card = (falsePoints f).card * (truePoints f).card := by
  unfold crossingPairs
  rw [card_image_of_injOn, card_product]
  intro p hp q hq hpq
  have hp₀ : f p.1 = false := (mem_filter.mp (mem_product.mp hp).1).2
  have hp₁ : f p.2 = true := (mem_filter.mp (mem_product.mp hp).2).2
  have hq₀ : f q.1 = false := (mem_filter.mp (mem_product.mp hq).1).2
  have hq₁ : f q.2 = true := (mem_filter.mp (mem_product.mp hq).2).2
  change ({p.1, p.2} : Finset X) = {q.1, q.2} at hpq
  have h1 : p.1 ∈ ({q.1, q.2} : Finset X) := hpq ▸ mem_insert_self _ _
  have h2 : p.2 ∈ ({q.1, q.2} : Finset X) := hpq ▸ mem_insert_of_mem (mem_singleton_self _)
  apply Prod.ext
  · rcases mem_insert.mp h1 with hh | hh
    · exact hh
    · have he := congrArg f (mem_singleton.mp hh)
      rw [hp₀, hq₁] at he
      contradiction
  · rcases mem_insert.mp h2 with hh | hh
    · have he := congrArg f hh
      rw [hp₁, hq₀] at he
      contradiction
    · exact mem_singleton.mp hh

theorem crossingPairs_mem (f : X → Bool) {S : Finset X} (hS : S ∈ crossingPairs f) :
    S ∈ pairBlocks X ∧ ∃ x ∈ S, ∃ y ∈ S, f x = false ∧ f y = true := by
  obtain ⟨p, hp, h⟩ := mem_image.mp hS
  obtain ⟨hp₀, hp₁⟩ := mem_product.mp hp
  have h₀ : f p.1 = false := (mem_filter.mp hp₀).2
  have h₁ : f p.2 = true := (mem_filter.mp hp₁).2
  have hn : p.1 ≠ p.2 := fun he => by
    have : false = true := h₀.symm.trans ((congrArg f he).trans h₁)
    contradiction
  subst S
  exact ⟨mem_pairBlocks.mpr (card_pair hn), p.1, mem_insert_self _ _, p.2,
    mem_insert_of_mem (mem_singleton_self _), h₀, h₁⟩

theorem crossingPairs_ge_pred (f : X → Bool) (h₀ : ∃ x, f x = false) (h₁ : ∃ x, f x = true) :
    n₀ - 1 ≤ (crossingPairs f).card := by
  have ha : 0 < (falsePoints f).card := by
    obtain ⟨x, hx⟩ := h₀
    exact card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
  have hb : 0 < (truePoints f).card := by
    obtain ⟨x, hx⟩ := h₁
    exact card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
  have ht : truePoints f = univ.filter (fun x => ¬f x = false) := by
    ext x
    simp only [truePoints, mem_filter, mem_univ, true_and]
    cases f x <;> decide
  have hab : (falsePoints f).card + (truePoints f).card = n₀ := by
    rw [falsePoints, ht, card_filter_add_card_filter_not, card_univ]
  rw [crossingPairs_card, ← hab]
  obtain ⟨a, ha'⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨b, hb'⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  rw [ha', hb']
  have hx : a.succ + b.succ - 1 = a + b + 1 := by omega
  rw [hx]
  nlinarith

noncomputable def pairLoss (g : Finset X → X → Bool) (f : X → Bool) : ℝ :=
  ∑ S, pairLaw S * ((S.filter fun x => g S x ≠ f x).card : ℝ) / S.card

theorem pairLoss_nonneg (g : Finset X → X → Bool) (f : X → Bool) : 0 ≤ pairLoss g f :=
  sum_nonneg fun S _ => div_nonneg (mul_nonneg (pairLaw_nonneg S) (by positivity)) (by positivity)

theorem crossing_weight {marked : Finset X} (g : Finset X → X → Bool) (f : X → Bool)
    {S : Finset X} (hS : S ∈ crossingPairs f) (hg : localAllowed marked S (g S)) :
    1 / (2 * (N₀ : ℝ)) ≤
      pairLaw S * ((S.filter fun x => g S x ≠ f x).card : ℝ) / S.card := by
  obtain ⟨hpair, x, hx, y, hy, hx₀, hy₁⟩ := crossingPairs_mem f hS
  obtain ⟨c, hc⟩ := localAllowed_constant hg
  have hne : (S.filter fun x => g S x ≠ f x).Nonempty := by
    cases c
    · exact ⟨y, mem_filter.mpr ⟨hy, (hc y hy).trans_ne (by simp [hy₁])⟩⟩
    · exact ⟨x, mem_filter.mpr ⟨hx, (hc x hx).trans_ne (by simp [hx₀])⟩⟩
  have hcount : (1 : ℝ) ≤ (S.filter fun x => g S x ≠ f x).card := by
    exact_mod_cast card_pos.mpr hne
  rw [pairLaw, ite_eq_left hpair, mem_pairBlocks.mp hpair]
  push_cast
  calc
    _ = (1 / (N₀ : ℝ)) * 1 / 2 := by rw [mul_one, div_div, mul_comm (N₀ : ℝ) 2]
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcount (by positivity)) (by norm_num)

theorem nonconstant_pairLoss_ge {marked : Finset X} (hn : 3 ≤ n₀)
    (g : Finset X → X → Bool) (hg : ∀ S, pairLaw S ≠ 0 → localAllowed marked S (g S))
    (f : X → Bool) (h₀ : ∃ x, f x = false) (h₁ : ∃ x, f x = true) :
    1 / (N₀ : ℝ) ≤ pairLoss g f := by
  have hN := pairNumber_pos (show 2 ≤ n₀ by omega)
  have hc : (2 : ℝ) ≤ (crossingPairs f).card := by
    exact_mod_cast (show 2 ≤ (crossingPairs f).card from (by omega : 2 ≤ n₀ - 1).trans
      (crossingPairs_ge_pred f h₀ h₁))
  calc
    _ = 2 * (1 / (2 * (N₀ : ℝ))) := by field_simp [hN.ne']
    _ ≤ (crossingPairs f).card * (1 / (2 * (N₀ : ℝ))) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = ∑ _S ∈ crossingPairs f, (1 / (2 * (N₀ : ℝ))) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ S ∈ crossingPairs f,
        pairLaw S * ((S.filter fun x => g S x ≠ f x).card : ℝ) / S.card := by
      apply sum_le_sum
      intro S hS
      have hpair := (crossingPairs_mem f hS).1
      apply crossing_weight g f hS (hg S _)
      rw [pairLaw, ite_eq_left hpair]
      exact one_div_ne_zero hN.ne'
    _ ≤ pairLoss g f := by
      unfold pairLoss
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun S _ _ =>
        div_nonneg (mul_nonneg (pairLaw_nonneg S) (by positivity)) (by positivity)

def onesStrategy (marked : Finset X) (S : Finset X) : X → Bool :=
  if S = marked then fun _ => false else fun _ => true

omit [Fintype X] in
theorem onesStrategy_allowed (marked S : Finset X) :
    localAllowed marked S (onesStrategy marked S) := by
  by_cases hS : S = marked
  · exact Or.inl (by simp [onesStrategy, hS])
  · exact Or.inr ⟨hS, by simp [onesStrategy, hS]⟩

theorem onesStrategy_loss {marked : Finset X} (hm : marked ∈ pairBlocks X) :
    pairLoss (onesStrategy marked) (fun _ => true) = 1 / (N₀ : ℝ) := by
  unfold pairLoss
  rw [sum_eq_single marked]
  · have h : (marked.filter fun x => onesStrategy marked marked x ≠ true) = marked := by
      ext x
      simp [onesStrategy]
    rw [h, pairLaw, ite_eq_left hm, mem_pairBlocks.mp hm]
    push_cast
    ring
  · intro S _ hS
    simp [onesStrategy, hS]
  · exact fun h => (h (mem_univ _)).elim

theorem allOnes_pairLoss_ge {marked : Finset X} (hm : marked ∈ pairBlocks X)
    (g : Finset X → X → Bool) (hg : ∀ S, pairLaw S ≠ 0 → localAllowed marked S (g S)) :
    1 / (N₀ : ℝ) ≤ pairLoss g (fun _ => true) := by
  have hn : 2 ≤ n₀ := by
    rw [← mem_pairBlocks.mp hm, ← card_univ]
    exact card_le_card (subset_univ _)
  have hmu : pairLaw marked = 1 / (N₀ : ℝ) := ite_eq_left hm
  have hgz : ∀ x ∈ marked, g marked x = false :=
    (hg marked (hmu.symm ▸ one_div_ne_zero (pairNumber_pos hn).ne')).elim id
      (fun h => (h.1 rfl).elim)
  have hf : (marked.filter fun x => g marked x ≠ true) = marked := by
    ext x
    simp +contextual [hgz]
  have hnon (S : Finset X) : 0 ≤
      pairLaw S * ((S.filter fun x => g S x ≠ true).card : ℝ) / S.card :=
    div_nonneg (mul_nonneg (pairLaw_nonneg S) (by positivity)) (by positivity)
  have hs : pairLaw marked * ((marked.filter fun x => g marked x ≠ true).card : ℝ) /
      marked.card ≤ pairLoss g (fun _ => true) :=
    single_le_sum (fun S _ => hnon S) (mem_univ marked)
  rw [hf, hmu, mem_pairBlocks.mp hm] at hs
  push_cast at hs
  linarith

noncomputable def zeroDistance (f : X → Bool) : ℝ :=
  ((univ.filter fun x => false ≠ f x).card : ℝ) / n₀

omit [DecidableEq X] in
theorem zeroDistance_le_one (hn : 3 ≤ n₀) (f : X → Bool) : zeroDistance f ≤ 1 := by
  apply (div_le_one (by exact_mod_cast (show 0 < n₀ by omega))).mpr
  exact_mod_cast (show (univ.filter fun x => false ≠ f x).card ≤ n₀ by
    rw [← card_univ]; exact card_filter_le _ _)

omit [DecidableEq X] in
theorem zeroDistance_ones (hn : 3 ≤ n₀) : zeroDistance (X := X) (fun _ => true) = 1 := by
  have h : (n₀ : ℝ) ≠ 0 := by exact_mod_cast (show n₀ ≠ 0 by omega)
  simp [zeroDistance, h]

theorem zeroDistance_le_bestFactor {marked : Finset X} (hn : 3 ≤ n₀) (hm : marked ∈ pairBlocks X)
    (g : Finset X → X → Bool) (hg : ∀ S, pairLaw S ≠ 0 → localAllowed marked S (g S))
    (f : X → Bool) : zeroDistance f ≤ (N₀ : ℝ) * pairLoss g f := by
  have hN := pairNumber_pos (show 2 ≤ n₀ by omega)
  by_cases hz : f = fun _ => false
  · subst f
    have hh := mul_nonneg hN.le (pairLoss_nonneg g (fun _ => false))
    simpa only [zeroDistance, not_false_eq_true, ne_self_iff_false, filter_false, card_empty,
      Nat.cast_zero, zero_div] using hh
  · have hl : 1 / (N₀ : ℝ) ≤ pairLoss g f := by
      by_cases ho : f = fun _ => true
      · simpa only [ho] using allOnes_pairLoss_ge hm g hg
      · have h₀ : ∃ x, f x = false := by
          by_contra! he
          apply ho
          funext x
          cases hx : f x
          · exact (he x hx).elim
          · rfl
        have h₁ : ∃ x, f x = true := by
          by_contra! he
          apply hz
          funext x
          cases hx : f x
          · rfl
          · exact (he x hx).elim
        exact nonconstant_pairLoss_ge hn g hg f h₀ h₁
    calc
      _ ≤ 1 := zeroDistance_le_one hn f
      _ = (N₀ : ℝ) * (1 / (N₀ : ℝ)) := by rw [one_div, mul_inv_cancel₀ hN.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hl hN.le

/-- The marked-pair instance has exact least decoding factor choose(n,2).
The reverse direction uses all ones and an optimal deterministic answer. -/
theorem localClassical_iff {marked : Finset X} (hn : 3 ≤ n₀) (hm : marked ∈ pairBlocks X) (R : ℝ) :
    ExtendedBlock.LocalClassical (zeroCode X) (localAllowed marked) pairLaw R ↔ (N₀ : ℝ) ≤ R := by
  have hN := pairNumber_pos (show 2 ≤ n₀ by omega)
  constructor
  · intro h
    obtain ⟨p, hp, hdec⟩ :=
      h (onesStrategy marked) (fun S _ => onesStrategy_allowed marked S) (fun _ => true)
    rw [zeroCode, mem_singleton] at hp
    subst p
    have hbound : zeroDistance (X := X) (fun _ => true) ≤
        R * pairLoss (onesStrategy marked) (fun _ => true) := by
      simpa only [zeroDistance, pairLoss, mul_div_assoc] using hdec
    rw [zeroDistance_ones hn, onesStrategy_loss hm, one_div, ← div_eq_mul_inv,
      le_div_iff₀ hN, one_mul] at hbound
    exact hbound
  · intro h g hg f
    refine ⟨fun _ => false, mem_singleton_self _, ?_⟩
    have hdec := (zeroDistance_le_bestFactor hn hm g hg f).trans
      (mul_le_mul_of_nonneg_right h (pairLoss_nonneg g f))
    simpa only [zeroDistance, pairLoss, mul_div_assoc] using hdec

/-- All block-test hypotheses hold with agreement parameter zero and the
exact classical constant. Local 11 answers need not extend to the code. -/
theorem exactExample_hyp {marked : Finset X} (hn : 3 ≤ n₀) (hm : marked ∈ pairBlocks X) :
    ExtendedBlock.Hyp (zeroCode X) (localAllowed marked) pairLaw 0 (N₀ : ℝ) := by
  refine ⟨pairLaw_isPairLaw (by omega), singleton_nonempty _, ?_, le_rfl, by norm_num, ?_,
    ?_, (localClassical_iff hn hm _).mpr le_rfl⟩
  · intro S _ p hp
    rw [zeroCode, mem_singleton] at hp
    subst p
    exact Or.inl fun _ _ => rfl
  · intro S _ g g' hg hg' hne
    simp only [localAllowed_agreement_zero hg hg' hne, Nat.cast_zero, zero_mul, le_refl]
  · have hn' : 0 < N₀ := Nat.choose_pos (by omega : 2 ≤ n₀)
    exact_mod_cast (show 1 ≤ N₀ by omega)

/-- Increasing the number of points produces unbounded exact classical
decoding factors, with a specific distinguished pair in each instance. -/
theorem arbitrarilyLarge (T : ℕ) :
    ∃ (n : ℕ) (marked : Finset (Fin n)), 3 ≤ n ∧ T ≤ n.choose 2 ∧
      ExtendedBlock.Hyp (zeroCode (Fin n)) (localAllowed marked) pairLaw 0 (n.choose 2 : ℝ) ∧
      ∀ R : ℝ, ExtendedBlock.LocalClassical (zeroCode (Fin n)) (localAllowed marked) pairLaw R ↔
        (n.choose 2 : ℝ) ≤ R := by
  let n := T + 3
  let a : Fin n := ⟨0, by dsimp [n]; omega⟩
  let b : Fin n := ⟨1, by dsimp [n]; omega⟩
  have hab : a ≠ b := fun he => (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val he)
  have hm : ({a, b} : Finset (Fin n)) ∈ pairBlocks (Fin n) := mem_pairBlocks.mpr (card_pair hab)
  have hn : 3 ≤ n := by dsimp [n]; omega
  have hchoose : T ≤ n.choose 2 := by
    change T ≤ (T + 2 + 1).choose (1 + 1)
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    omega
  refine ⟨n, {a, b}, hn, hchoose, ?_, ?_⟩
  · simpa only [Fintype.card_fin] using exactExample_hyp
      (show 3 ≤ Fintype.card (Fin n) by simpa only [Fintype.card_fin]) hm
  · intro R
    simpa only [Fintype.card_fin] using localClassical_iff
      (show 3 ≤ Fintype.card (Fin n) by simpa only [Fintype.card_fin]) hm R

end Papers.LowTotalDegree.ClassicalPairSharpness
