module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-! The factor-two replacement of tuple labels by marginal modes in Section 5. -/

@[expose] public section

namespace Papers.LowTotalDegree.RevisedTensor

open Finset

/-- The mass of a tuple is bounded by the mass of its value in any one coordinate. -/
theorem tuple_mass_le_marginal {I A : Type*} [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A] (p : (I → A) → ℝ) (hp : ∀ t, 0 ≤ p t)
    (t : I → A) (i : I) :
    p t ≤ ∑ u ∈ univ.filter (fun u : I → A => u i = t i), p u := by
  classical
  exact single_le_sum (fun u _ => hp u) (by simp)

/-- Any different specified symbols in one coordinate have disjoint marginal events. -/
theorem marginal_pair_le_one {I A : Type*} [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A] (p : (I → A) → ℝ) (hp : ∀ t, 0 ≤ p t)
    (htotal : ∑ t, p t = 1) (i : I) {a b : A} (hab : a ≠ b) :
    (∑ u ∈ univ.filter (fun u : I → A => u i = a), p u) +
    (∑ u ∈ univ.filter (fun u : I → A => u i = b), p u) ≤ 1 := by
  classical
  let S := univ.filter (fun u : I → A => u i = a)
  let T := univ.filter (fun u : I → A => u i = b)
  have hdisj : Disjoint S T := by
    apply disjoint_left.mpr
    intro u hu hv
    exact hab ((mem_filter.mp hu).2.symm.trans (mem_filter.mp hv).2)
  change (∑ u ∈ S, p u) + (∑ u ∈ T, p u) ≤ 1
  rw [← sum_union hdisj, ← htotal]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun u _ _ => hp u)

/-- At a fixed question tuple, choosing a mode in every marginal costs at most twice the
error of the original reported tuple. The distribution need not be a product distribution. -/
theorem marginal_modes_error {I A : Type*} [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A] (p : (I → A) → ℝ) (hp : ∀ t, 0 ≤ p t)
    (htotal : ∑ t, p t = 1) (reported modes : I → A)
    (hmode : ∀ i a,
      (∑ u ∈ univ.filter (fun u : I → A => u i = a), p u) ≤
      ∑ u ∈ univ.filter (fun u : I → A => u i = modes i), p u) :
    1 - p modes ≤ 2 * (1 - p reported) := by
  classical
  by_cases h : p reported ≤ 1 / 2
  · linarith [hp modes]
  · have heq : reported = modes := by
      funext i
      by_contra hi
      have hr := tuple_mass_le_marginal p hp reported i
      have hpair := marginal_pair_le_one p hp htotal i hi
      linarith [hmode i (reported i)]
    rw [← heq]
    have hr : p reported ≤ 1 := by
      rw [← htotal]
      exact single_le_sum (fun u _ => hp u) (mem_univ reported)
    linarith

end Papers.LowTotalDegree.RevisedTensor
