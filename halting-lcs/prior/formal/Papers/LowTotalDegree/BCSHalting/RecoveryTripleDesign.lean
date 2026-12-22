module

public import Papers.LowTotalDegree.Sampling
public import Papers.LowTotalDegree.BCSHalting.RecoveryPuncturedTriples
import Mathlib.Tactic

/-! The block law induced by a unique triple through each distinct pair. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.RecoveryTripleDesign

open Finset

variable {X : Type} [Fintype X] [DecidableEq X]

structure Design (X : Type) where
  block : X → X → Finset X
  card : ∀ a b, a ≠ b → (block a b).card = 3
  first_mem : ∀ a b, a ≠ b → a ∈ block a b
  second_mem : ∀ a b, a ≠ b → b ∈ block a b
  unique : ∀ a b, a ≠ b → ∀ x y, x ≠ y →
    x ∈ block a b → y ∈ block a b → block x y = block a b

namespace Design

abbrev pairs (X : Type) [Fintype X] [DecidableEq X] : Finset (X × X) :=
  (univ : Finset X).offDiag

noncomputable def denom (X : Type) [Fintype X] : ℝ :=
  (Fintype.card X : ℝ) * ((Fintype.card X : ℝ) - 1)

omit [DecidableEq X] in
theorem denom_pos (hn : 2 ≤ Fintype.card X) : 0 < denom X := by
  unfold denom
  have hh : (2 : ℝ) ≤ Fintype.card X := by exact_mod_cast hn
  exact mul_pos (by linarith) (by linarith)

/-- Choose a uniformly random ordered distinct pair, then keep its block. -/
noncomputable def mass (D : Design X) (S : Finset X) : ℝ :=
  ((pairs X).filter fun j => D.block j.1 j.2 = S).card / denom X

theorem mass_nonneg (D : Design X) (hn : 2 ≤ Fintype.card X) (S : Finset X) :
    0 ≤ D.mass S := div_nonneg (Nat.cast_nonneg _) (denom_pos hn).le

theorem pair_fiber (D : Design X) (a b : X) (hab : a ≠ b) :
    (pairs X).filter (fun j => D.block j.1 j.2 = D.block a b) = (D.block a b).offDiag := by
  ext ⟨x, y⟩
  simp only [mem_filter, mem_offDiag, mem_univ, true_and]
  constructor
  · rintro ⟨hxy, he⟩
    exact ⟨he ▸ D.first_mem x y hxy, he ▸ D.second_mem x y hxy, hxy⟩
  · rintro ⟨hx, hy, hxy⟩
    exact ⟨hxy, D.unique a b hab x y hxy hx hy⟩

theorem mass_of_pair (D : Design X) (a b : X) (hab : a ≠ b) :
    D.mass (D.block a b) = 6 / denom X := by
  rw [mass, D.pair_fiber a b hab, offDiag_card, D.card a b hab]
  norm_num

theorem exists_pair_of_mass_ne_zero (D : Design X) {S : Finset X} (h : D.mass S ≠ 0) :
    ∃ a b, a ≠ b ∧ D.block a b = S := by
  have hh : ((pairs X).filter fun j => D.block j.1 j.2 = S).Nonempty := by
    by_contra! hn
    simp [mass, hn] at h
  rcases hh with ⟨⟨a, b⟩, hh⟩
  exact ⟨a, b, (mem_offDiag.mp (mem_filter.mp hh).1).2.2, (mem_filter.mp hh).2⟩

theorem mass_normalized (D : Design X) (hn : 2 ≤ Fintype.card X) :
    ∑ S, D.mass S = 1 := by
  have hcount : ((pairs X).card : ℝ) = denom X := by
    rw [offDiag_card, Nat.cast_sub (by simpa using Nat.le_mul_self (Fintype.card X)),
      Nat.cast_mul, card_univ, denom]
    ring
  have hsum : (∑ S : Finset X, ((pairs X).filter fun j => D.block j.1 j.2 = S).card) =
      (pairs X).card := by
    simp_rw [card_filter]
    rw [sum_comm]
    simp
  unfold mass
  rw [← sum_div, ← Nat.cast_sum, hsum, hcount, div_self (denom_pos hn).ne']

theorem pairLaw (D : Design X) (hn : 2 ≤ Fintype.card X) : IsPairLaw D.mass where
  two_le_card := hn
  nonneg := D.mass_nonneg hn
  sum_eq_one := D.mass_normalized hn
  two_le_of_ne_zero S h := by
    obtain ⟨x, y, hxy, rfl⟩ := D.exists_pair_of_mass_ne_zero h
    rw [D.card x y hxy]
    decide
  pair_uniform a b hab := by
    unfold pairProb
    rw [sum_eq_single (D.block a b)]
    · rw [D.card a b hab, D.mass_of_pair a b hab]
      simp only [D.first_mem a b hab, D.second_mem a b hab, and_self, ite_true]
      change 6 / denom X * 1 / ((3 : ℝ) * (3 - 1)) = 1 / denom X
      ring
    · intro S _ hS
      by_cases hm : D.mass S = 0
      · simp [hm]
      by_cases he : a ∈ S ∧ b ∈ S
      · obtain ⟨x, y, hxy, rfl⟩ := D.exists_pair_of_mass_ne_zero hm
        exact (hS (D.unique x y hxy a b hab he.1 he.2).symm).elim
      · simp [he]
    · simp

theorem sum_mass_mul (D : Design X) (f : Finset X → ℝ) :
    (∑ S, D.mass S * f S) = (∑ j ∈ pairs X, f (D.block j.1 j.2)) / denom X := by
  classical
  have h (S : Finset X) :
      (((pairs X).filter fun j => D.block j.1 j.2 = S).card : ℝ) * f S =
        ∑ j ∈ pairs X, if D.block j.1 j.2 = S then f S else 0 := by
    simp only [← sum_filter, sum_const, nsmul_eq_mul]
  simp only [mass, div_mul_eq_mul_div, h, ← sum_div]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro j _
  simp [eq_comm]

end Design

end Papers.LowTotalDegree.BCSHalting.RecoveryTripleDesign
