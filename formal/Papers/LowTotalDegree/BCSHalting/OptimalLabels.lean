module

public import Papers.LowTotalDegree.BCSHalting.EnsembleOptimization
public import Papers.LowTotalDegree.RevisedTensor.StateCheckProbe
public import Papers.LowTotalDegree.RevisedTensor.ChallengerProbe
import Mathlib.Tactic

/-! Individual table labels minimize the point loss on their supporting vectors. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting

open Matrix Finset RevisedTensor
open scoped ComplexOrder MatrixOrder

variable {N Q A : Type*} [Fintype N] [Fintype Q] [Fintype A] [DecidableEq N]

omit [Fintype A] in
open scoped Classical in
theorem abstainingCost_table_realForm (p : Q → ℝ) (M : Q → A → Matrix N N ℂ)
    (f : Q → A) (u : N → ℂ) :
    realForm (abstainingCosts p M (some f)) u u =
      realForm (1 : Matrix N N ℂ) u u - ∑ x, p x * realForm (M x (f x)) u u := by
  unfold abstainingCosts
  rw [realForm_sub_right, ← realForm_sum]
  simp only [← realForm_matrix_smul]

open scoped Classical in
theorem optimal_table_point_maximum
    (ρ : Matrix N N ℂ) (p : Q → ℝ) (M : Q → A → Matrix N N ℂ)
    (W : Option (Q → A) → Matrix N N ℂ) (hW : Ensemble ρ W)
    (hmin : ∀ V, Ensemble ρ V → ensembleCost (abstainingCosts p M) W ≤
      ensembleCost (abstainingCosts p M) V)
    (f : Q → A) (Z : Matrix N N ℂ) (hZ : Z.PosSemidef) (hZi : Z * Z = W (some f))
    (u : N → ℂ) (hR : ∃ v : N → ℂ, Z *ᵥ v = u)
    (x : Q) (hpx : 0 < p x) (a : A) :
    realForm (M x a) u u ≤ realForm (M x (f x)) u u := by
  let g := Function.update f x a
  have h := optimal_ensemble_range_minimum ρ (abstainingCosts p M) W hW hmin
    (some f) (some g) Z hZ hZi u hR
  rw [abstainingCost_table_realForm, abstainingCost_table_realForm] at h
  have hdiff : (∑ y, p y * realForm (M y (g y)) u u) -
      (∑ y, p y * realForm (M y (f y)) u u) =
        p x * (realForm (M x a) u u - realForm (M x (f x)) u u) := by
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single x]
    · simp [g, mul_sub]
    · intro y _ hy
      simp [g, Function.update_of_ne hy]
    · simp
  have hv : 0 ≤ p x * (realForm (M x (f x)) u u - realForm (M x a) u u) := by
    linarith only [h, hdiff]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hv hpx)

open scoped Classical in
theorem optimal_table_mean_error
    (ρ : Matrix N N ℂ) (p : Q → ℝ) (M : Q → A → Matrix N N ℂ)
    (W : Option (Q → A) → Matrix N N ℂ) (hW : Ensemble ρ W)
    (hmin : ∀ V, Ensemble ρ V → ensembleCost (abstainingCosts p M) W ≤
      ensembleCost (abstainingCosts p M) V)
    (f : Q → A) (Z : Matrix N N ℂ) (hZ : Z.PosSemidef) (hZi : Z * Z = W (some f))
    (u : N → ℂ) (hR : ∃ v : N → ℂ, Z *ᵥ v = u)
    (hu : realForm (1 : Matrix N N ℂ) u u = 1) :
    1 - (∑ x, p x * realForm (M x (f x)) u u) ≤ 1 / 8 := by
  have h := optimal_ensemble_range_minimum ρ (abstainingCosts p M) W hW hmin
    (some f) none Z hZ hZi u hR
  rw [abstainingCost_table_realForm, hu] at h
  simpa only [abstainingCosts, realForm_matrix_smul, hu, mul_one] using h

end Papers.LowTotalDegree.BCSHalting
