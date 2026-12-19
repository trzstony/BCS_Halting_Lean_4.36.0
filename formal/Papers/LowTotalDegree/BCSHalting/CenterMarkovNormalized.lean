module
public import Papers.LowTotalDegree.BCSHalting.CenterMarkovBoundary
import Mathlib.Tactic

/-! Normalization and aggregate exit energy for the actual center walk. -/
@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.CenterMarkovNormalized
open CenterSignRounding CenterMarkovWalk CenterMarkovBoundary WeightedCutBoundary
open scoped BigOperators Matrix.Norms.Frobenius
variable {J n S : Type} [Fintype J] [DecidableEq J] [Fintype n] [DecidableEq n]
  [Fintype S]
variable (A : Atoms J n) (U : S → unitary (Matrix n n ℂ))

noncomputable def μ (j : J) : ℝ := weight A j / Fintype.card n

noncomputable def w (i j : J) : ℝ :=
  WeightedMarkovLazy.lazyWeight (reversibleWeight A U) (weight A) i j / Fintype.card n

theorem μ_sum [Nonempty n] : ∑ j, μ A j = 1 := by
  have h := CenterSignRounding.trace_form A (fun _ => 1)
  rw [form_one, Matrix.trace_one] at h
  simp only [Complex.natCast_re, mul_one] at h
  unfold μ
  rw [← Finset.sum_div, ← h, div_self]
  positivity

theorem w_symm (i j : J) : w A U i j = w A U j i := by
  rw [w, w, WeightedMarkovLazy.lazy_symm _ _ (reversible_symm A U) i j]

theorem w_nonneg (i j : J) : 0 ≤ w A U i j :=
  div_nonneg (WeightedMarkovLazy.lazy_nonneg _ _ (reversible_nonneg A U) (weight_nonneg A) i j)
    (by positivity)

theorem w_rows [Nonempty S] (i : J) : ∑ j, w A U i j = μ A i := by
  unfold w μ
  rw [← Finset.sum_div, WeightedMarkovLazy.lazy_rows _ _ (reversible_rows A U)]

theorem normalized_cut_commutator (s : J → Bool) :
    boundary (w A U) s =
      (𝔼 u, ‖(U u : Matrix n n ℂ) * cutProj A s - cutProj A s *
        (U u : Matrix n n ℂ)‖ ^ 2 / (Fintype.card n : ℝ)) / 4 := by
  have he :
      boundary (w A U) s =
        boundary (WeightedMarkovLazy.lazyWeight (reversibleWeight A U) (weight A)) s /
          Fintype.card n := by
    unfold boundary
    simp only [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    split <;> simp [w]
  rw [he, lazy_cut_commutator, ← Finset.expect_div]
  ring

theorem aggregate_commutator {K : Type} [Fintype K] (blocks : K → J → Bool) :
    (∑ k, boundary (w A U) (blocks k)) =
      (𝔼 u, ∑ k, ‖(U u : Matrix n n ℂ) * cutProj A (blocks k) - cutProj A (blocks k) *
        (U u : Matrix n n ℂ)‖ ^ 2 / (Fintype.card n : ℝ)) / 4 := by
  simp_rw [normalized_cut_commutator, ← Finset.sum_div, ← Finset.expect_sum_comm,
    ← Finset.sum_div]

end Papers.LowTotalDegree.BCSHalting.CenterMarkovNormalized
