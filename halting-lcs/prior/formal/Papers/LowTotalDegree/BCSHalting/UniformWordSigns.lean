module

public import CslibFrontier.Probability.BitString.Rademacher
import Mathlib.Tactic

/-! The finite random-sign step controlling a different worst word on each block. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.UniformWordSigns

open Finset Cslib.BitString
open scoped BigOperators InnerProductSpace

variable {Y G S H V : Type} [Fintype Y] [Fintype G] [Fintype S]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [AddCommMonoid V] [Module ℝ V]

open Classical in
noncomputable def selectedSum (q : Y → V) (pick : Y → G) (g : G) (σ : Y → Bool) : V :=
  ∑ y, signVal (σ y) • if pick y = g then q y else 0

open Classical in
omit [Fintype G] in
theorem second_moment_selected (q : Y → V) (pick : Y → G) (g : G) (T : V →ₗ[ℝ] H) :
    (𝔼 σ : Y → Bool, ‖T (selectedSum q pick g σ)‖ ^ 2) =
      ∑ y, if pick y = g then ‖T (q y)‖ ^ 2 else 0 := by
  unfold selectedSum
  simp_rw [map_sum, map_smul, expect_norm_sum_signVal_smul_sq, apply_ite T, map_zero]
  apply sum_congr rfl
  intro y _
  split <;> simp

open Classical in
/-- A separate SOS test at each selected word, applied only to its signed
subfamily, pays one slack per word and not one per block-word pair. -/
theorem worst_word_bound (q : Y → V) (pick : Y → G)
    (word : G → V →ₗ[ℝ] H) (gen : S → V →ₗ[ℝ] H) (C β : ℝ)
    (h : ∀ g σ, ‖word g (selectedSum q pick g σ)‖ ^ 2 ≤
      C * (∑ s, ‖gen s (selectedSum q pick g σ)‖ ^ 2) + β) :
    (∑ y, ‖word (pick y) (q y)‖ ^ 2) ≤
      C * (∑ s, ∑ y, ‖gen s (q y)‖ ^ 2) + (Fintype.card G : ℝ) * β := by
  have havg (g : G) :
      (𝔼 σ : Y → Bool, ‖word g (selectedSum q pick g σ)‖ ^ 2) ≤
        (𝔼 σ : Y → Bool, (C * (∑ s, ‖gen s (selectedSum q pick g σ)‖ ^ 2) + β)) := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
    exact div_le_div_of_nonneg_right (sum_le_sum (fun σ _ => h g σ)) (Nat.cast_nonneg _)
  simp only [Finset.expect_add_distrib, Fintype.expect_const,
    ← Finset.mul_expect, Finset.expect_sum_comm, second_moment_selected] at havg
  have hsum := sum_le_sum fun g (_ : g ∈ univ) => havg g
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at hsum
  rw [sum_comm] at hsum
  simp only [sum_ite_eq, mem_univ, ite_true] at hsum
  have hgen : (∑ g, ∑ s : S, ∑ y, if pick y = g then ‖gen s (q y)‖ ^ 2 else 0) =
      ∑ s, ∑ y, ‖gen s (q y)‖ ^ 2 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro s _
    rw [sum_comm]
    simp
  rwa [hgen] at hsum

open Classical in
theorem exists_maximizing_bound [Nonempty G] (q : Y → V)
    (word : G → V →ₗ[ℝ] H) (gen : S → V →ₗ[ℝ] H) (C β : ℝ)
    (h : ∀ pick g σ, ‖word g (selectedSum q pick g σ)‖ ^ 2 ≤
      C * (∑ s, ‖gen s (selectedSum q pick g σ)‖ ^ 2) + β) :
    ∃ pick : Y → G, (∀ y g, ‖word g (q y)‖ ^ 2 ≤ ‖word (pick y) (q y)‖ ^ 2) ∧
      (∑ y, ‖word (pick y) (q y)‖ ^ 2) ≤
        C * (∑ s, ∑ y, ‖gen s (q y)‖ ^ 2) + (Fintype.card G : ℝ) * β := by
  have hm (y : Y) : ∃ g, ∀ j : G, ‖word j (q y)‖ ^ 2 ≤ ‖word g (q y)‖ ^ 2 := by
    obtain ⟨g, _, hg⟩ := exists_max_image univ (fun j => ‖word j (q y)‖ ^ 2) univ_nonempty
    exact ⟨g, fun j => hg j (mem_univ _)⟩
  choose pick hp using hm
  exact ⟨pick, hp, worst_word_bound q pick word gen C β (h pick)⟩

end Papers.LowTotalDegree.BCSHalting.UniformWordSigns
