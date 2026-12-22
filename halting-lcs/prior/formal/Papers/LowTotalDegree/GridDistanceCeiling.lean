module

public import Papers.LowTotalDegree.GridGeometry
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

/-! Convert a real relative distance lower bound into an integer
Hamming bound without compromising the robustness constant. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Finset
open scoped BigOperators

variable {A S : Type} [Fintype A]

theorem distance_count (f g : A → S) [DecidableEq S] :
    distance f g = ((univ.filter (fun x => f x ≠ g x)).card : ℝ) / Fintype.card A := by
  rw [distance, Fintype.expect_eq_sum_div_card]
  congr 1
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : f x = g x <;> simp [h, mismatch]

open scoped Classical in
theorem exists_distance_count_lower [Nonempty A] (C : Set (A → S))
    (τ : ℝ) (hτ : 0 < τ) (hτ₁ : τ ≤ 1)
    (h : ∀ f ∈ C, ∀ g ∈ C, f ≠ g → τ ≤ distance f g) :
    ∃ d : ℕ, 0 < d ∧ d ≤ Fintype.card A ∧ τ ≤ (d : ℝ) / Fintype.card A ∧
      ∀ f ∈ C, ∀ g ∈ C, f ≠ g →
        (univ.filter (fun x => f x = g x)).card + d ≤ Fintype.card A := by
  classical
  let n := Fintype.card A
  let d := ⌈τ * (n : ℝ)⌉₊
  have hn : 0 < (n : ℝ) := by dsimp [n]; positivity
  have hd : 0 < d := Nat.one_le_ceil_iff.mpr (mul_pos hτ hn)
  have hd' : d ≤ n := by
    apply Nat.ceil_le.mpr
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right hτ₁ hn.le)
  refine ⟨d, hd, hd', (le_div_iff₀ hn).2 (Nat.le_ceil _), ?_⟩
  intro f hf g hg hne
  have hfg := h f hf g hg hne
  rw [distance_count] at hfg
  have hc : d ≤ (univ.filter (fun x => f x ≠ g x)).card := Nat.ceil_le.mpr
    ((le_div_iff₀ hn).1 hfg)
  have he := card_filter_add_card_filter_not (s := (univ : Finset A)) (p := fun x => f x = g x)
  rw [card_univ] at he
  exact (Nat.add_le_add_left hc _).trans_eq he

end Papers.LowTotalDegree.Grid
