module

public import Papers.LowTotalDegree.BCSHalting.NonhyperlinearSVKraus
public import Mathlib.Order.Filter.Finite
import Mathlib.Tactic

/-! Uniform convergence of rejected outcome probabilities suffices for
entangled value one under the original normalized game law. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.NonhyperlinearSVValue

open QuantumParallelRepetition _root_.Filter
open scoped BigOperators

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

theorem rejection_eq (game : Game X Y A B) (S : Strategy game) :
    1 - S.winProbability = ∑ x, ∑ y, game.questionWeight x y *
      ∑ a, ∑ b, if game.predicate x y a b then 0 else S.outcomeProbability x y a b := by
  unfold Strategy.winProbability
  rw [← game.weight_normalized, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro y _
  nth_rw 1 [← mul_one (game.questionWeight x y)]
  rw [← mul_sub, ← S.outcomeProbability_normalized x y, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b _
  cases game.predicate x y a b <;> simp

theorem rejection_le (game : Game X Y A B) (S : Strategy game) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ x y a b, 0 < game.questionWeight x y → game.predicate x y a b = false →
      S.outcomeProbability x y a b ≤ d) :
    1 - S.winProbability ≤ (Fintype.card A : ℝ) * Fintype.card B * d := by
  rw [rejection_eq, ← one_mul ((Fintype.card A : ℝ) * Fintype.card B * d),
    ← game.weight_normalized, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x _
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro y _
  by_cases hy : 0 < game.questionWeight x y
  · apply mul_le_mul_of_nonneg_left _ hy.le
    calc
      _ ≤ ∑ _a : A, ∑ _b : B, d := by
        apply Finset.sum_le_sum
        intro a _
        apply Finset.sum_le_sum
        intro b _
        cases hb : game.predicate x y a b
        · simpa only [hb, Bool.false_eq_true, ↓reduceIte] using h x y a b hy hb
        · exact hd
      _ = _ := by simp [mul_assoc]
  · rw [le_antisymm (not_lt.mp hy) (game.weight_nonneg x y), zero_mul, zero_mul]

theorem value_one_of_rejection_small (game : Game X Y A B)
    (h : ∀ ε : ℝ, 0 < ε → ∃ S : Strategy game, 1 - S.winProbability ≤ ε) :
    entangledValue game = 1 := by
  have hu := entangledValue_le_one game
  apply le_antisymm hu
  by_contra! hn
  obtain ⟨S,hS⟩ := h ((1 - entangledValue game) / 2) (by linarith)
  have hw : S.winProbability ≤ entangledValue game := by
    unfold entangledValue
    exact le_csSup (winProbabilities_bddAbove game) ⟨S, rfl⟩
  linarith

end Papers.LowTotalDegree.BCSHalting.NonhyperlinearSVValue
