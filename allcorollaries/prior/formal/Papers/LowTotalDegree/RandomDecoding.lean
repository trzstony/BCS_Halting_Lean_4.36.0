module

public import Papers.LowTotalDegree.EndToEnd
import Mathlib.Tactic

/-!
# Passing from random legal local answers to classical decoding

The conditional decoding step of Proposition 4.2 of `revised/tensor-stability.tex`.
With a fixed table and a conditional distribution of legal answers on each block,
choose a best deterministic answer and invoke the original classical hypothesis.
The block law itself is unchanged. The uniform-point marginal bounds the cost of
relabeling the table by an actual codeword.
-/

@[expose] public section

namespace Papers.LowTotalDegree.EndToEnd

open Finset

section

variable {X Sig : Type} [Fintype X] [DecidableEq X] [Fintype Sig] [DecidableEq Sig]

/-- Local error of a global predictor on a fixed block answer. -/
noncomputable def localError (S : Finset X) (g f : X → Sig) : ℝ :=
  ((S.filter fun x => g x ≠ f x).card : ℝ) / S.card

/-- Loss if the block answer is sampled from `p S` while retaining the original block law. -/
noncomputable def randomLoss (μ : Finset X → ℝ) (p : Finset X → (X → Sig) → ℝ)
    (f : X → Sig) : ℝ :=
  ∑ S, μ S * ∑ g, p S g * localError S g f

omit [Fintype Sig] in
lemma localError_as_sum (S : Finset X) (g f : X → Sig) :
    localError S g f =
      ∑ x, ((if x ∈ S then (1 : ℝ) else 0) / S.card) * (if g x ≠ f x then 1 else 0) := by
  have he : ((S.filter fun x => g x ≠ f x).card : ℝ) =
      ∑ x, (if x ∈ S then (1 : ℝ) else 0) * (if g x ≠ f x then 1 else 0) := by
    calc
      _ = ∑ x ∈ S.filter (fun x => g x ≠ f x), (1 : ℝ) := by simp
      _ = _ := by
        rw [show S.filter (fun x => g x ≠ f x) =
            univ.filter (fun x => x ∈ S ∧ g x ≠ f x) by ext; simp]
        rw [Finset.sum_filter]
        exact sum_congr rfl fun x _ => by
          by_cases h : x ∈ S <;> by_cases h' : g x ≠ f x <;> simp [h, h']
  rw [localError, he, Finset.sum_div]
  exact sum_congr rfl fun x _ => by ring

private theorem exists_best {C : Finset (X → Sig)} {S : Finset X}
    (p : (X → Sig) → ℝ) (hp : ∀ g, 0 ≤ p g) (hn : ∑ g, p g = 1)
    (hlegal : ∀ g, p g ≠ 0 → Legal C S g) (f : X → Sig) :
    ∃ g, Legal C S g ∧ localError S g f ≤ ∑ g', p g' * localError S g' f := by
  classical
  let s := univ.filter fun g => p g ≠ 0
  have hs : s.Nonempty := by
    by_contra h
    have hz : ∀ g, p g = 0 := fun g => by
      by_contra hne
      exact h ⟨g, mem_filter.mpr ⟨mem_univ _, hne⟩⟩
    simp [hz] at hn
  obtain ⟨g, hg, hmin⟩ := exists_min_image s (fun g => localError S g f) hs
  refine ⟨g, hlegal g (mem_filter.mp hg).2, ?_⟩
  calc
    _ = ∑ a, p a * localError S g f := by rw [← Finset.sum_mul, hn, one_mul]
    _ ≤ _ := by
      refine sum_le_sum fun a _ => ?_
      by_cases ha : p a = 0
      · simp [ha]
      · exact mul_le_mul_of_nonneg_left (hmin a (mem_filter.mpr ⟨mem_univ _, ha⟩)) (hp a)

omit [Fintype Sig] in
/-- The error of replacing a table by a fixed word is evaluated against the same uniform point
law, even after conditioning on the block answer through a normalized distribution. -/
lemma average_localError_eq_uniform {μ : Finset X → ℝ} (hμ : IsPairLaw μ) (g f : X → Sig) :
    ∑ S, μ S * localError S g f =
      ((univ.filter fun x => g x ≠ f x).card : ℝ) / Fintype.card X := by
  simp only [localError_as_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ x, (∑ S, μ S * ((if x ∈ S then (1 : ℝ) else 0) / S.card)) *
        (if g x ≠ f x then 1 else 0) := by
      simp only [Finset.sum_mul, mul_assoc]
    _ = _ := by
      simp only [hμ.marginal_eq, one_div, ← Finset.mul_sum]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, div_eq_mul_inv, mul_comm]

omit [Fintype X] [DecidableEq X] [Fintype Sig] in
lemma localError_triangle (S : Finset X) (a b c : X → Sig) :
    localError S a c ≤ localError S a b + localError S c b := by
  classical
  unfold localError
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hsub : S.filter (fun x => a x ≠ c x) ⊆
      S.filter (fun x => a x ≠ b x) ∪ S.filter (fun x => c x ≠ b x) := by
    intro x hx
    obtain ⟨hxS, hxne⟩ := mem_filter.mp hx
    by_cases h : a x = b x
    · exact mem_union_right _ (mem_filter.mpr ⟨hxS, fun he => hxne (h.trans he.symm)⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hxS, h⟩)
  exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)

/-- Conditional classical decoding costs a factor of at most `1+R` in symbol error. -/
theorem decode_randomLoss {C : Finset (X → Sig)} {μ : Finset X → ℝ}
    (hμ : IsPairLaw μ) {R : ℝ} (hR : 0 ≤ R) (hC : Classical C μ R)
    (p : Finset X → (X → Sig) → ℝ) (hp : ∀ S g, 0 ≤ p S g)
    (hn : ∀ S, μ S ≠ 0 → ∑ g, p S g = 1)
    (hlegal : ∀ S, μ S ≠ 0 → ∀ g, p S g ≠ 0 → Legal C S g)
    (f : X → Sig) :
    ∃ P ∈ C, randomLoss μ p P ≤ (1 + R) * randomLoss μ p f := by
  have hbest : ∀ S, ∃ g : X → Sig, μ S ≠ 0 →
      Legal C S g ∧ localError S g f ≤ ∑ a, p S a * localError S a f := by
    intro S
    by_cases hS : μ S = 0
    · exact ⟨f, fun h => (h hS).elim⟩
    · obtain ⟨g, hg, hmin⟩ := exists_best (p S) (hp S) (hn S hS) (hlegal S hS) f
      exact ⟨g, fun _ => ⟨hg, hmin⟩⟩
  choose g hg using hbest
  have hloss : loss μ g f ≤ randomLoss μ p f := by
    unfold loss randomLoss
    refine sum_le_sum fun S _ => ?_
    by_cases hS : μ S = 0
    · simp [hS]
    · exact mul_le_mul_of_nonneg_left (hg S hS).2 (hμ.nonneg S)
  obtain ⟨P, hP, hPf⟩ := hC g (fun S hS => (hg S hS).1) f
  refine ⟨P, hP, ?_⟩
  have hdiff := hPf.trans (mul_le_mul_of_nonneg_left hloss hR)
  rw [← average_localError_eq_uniform hμ] at hdiff
  have hsum : randomLoss μ p P ≤ randomLoss μ p f + ∑ S, μ S * localError S P f := by
    unfold randomLoss
    rw [← Finset.sum_add_distrib]
    refine sum_le_sum fun S _ => ?_
    by_cases hS : μ S = 0
    · simp [hS]
    · rw [← mul_add, ← one_mul (localError S P f), ← hn S hS, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (localError_triangle S a f P) (hp S a)) (hμ.nonneg S)
  linarith

end

end Papers.LowTotalDegree.EndToEnd
