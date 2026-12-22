module
public import Papers.LowTotalDegree.BCSHalting.WeightedCutGreedy
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-! The quantitative component selection in §6, with arbitrary
positive weights and no dependence on the number of blocks. -/
@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.DetectingComponent
open Finset WeightedCutGreedy Filter
open scoped BigOperators Topology
variable {Y : Type} [Fintype Y] [DecidableEq Y]

noncomputable def detecting (d : Y → ℝ) : Finset Y :=
  univ.filter (fun y => (1 / 8 : ℝ) ≤ d y)

omit [DecidableEq Y] in
theorem weighted_detecting_mass (μ d : Y → ℝ) (hμ : ∀ y, 0 ≤ μ y)
    (hsum : ∑ y, μ y = 1) (hd : ∀ y, d y ≤ 4) (ζ : ℝ)
    (havg : 1 / 4 - ζ ≤ ∑ y, μ y * d y) :
    (1 - 8 * ζ) / 31 ≤ mass μ (detecting d) := by
  classical
  have hpoint (y : Y) : μ y * d y ≤
      (31 / 8 : ℝ) * (if y ∈ detecting d then μ y else 0) + μ y / 8 := by
    by_cases hy : y ∈ detecting d
    · rw [ite_eq_left hy]
      linarith [mul_le_mul_of_nonneg_left (hd y) (hμ y)]
    · rw [ite_eq_right hy]
      have hh : d y < 1 / 8 := by simpa [detecting] using hy
      linarith [mul_le_mul_of_nonneg_left hh.le (hμ y)]
  have h := sum_le_sum (fun y (_ : y ∈ univ) => hpoint y)
  rw [sum_add_distrib, ← mul_sum, ← sum_div, hsum, ← sum_filter] at h
  have hf : univ.filter (fun y => y ∈ detecting d) = detecting d := by ext; simp
  rw [hf] at h
  unfold mass
  linarith

theorem weighted_detecting_nonexceptional (μ d : Y → ℝ) (hμ : ∀ y, 0 ≤ μ y)
    (hsum : ∑ y, μ y = 1) (hd : ∀ y, d y ≤ 4) (ζ : ℝ)
    (havg : 1 / 4 - ζ ≤ ∑ y, μ y * d y) (exceptional : Finset Y) :
    (1 - 8 * ζ) / 31 - mass μ exceptional ≤ mass μ (detecting d \ exceptional) := by
  have h := weighted_detecting_mass μ d hμ hsum hd ζ havg
  have hf := mass_split μ (detecting d) exceptional
  have he := mass_mono μ hμ (inter_subset_right : detecting d ∩ exceptional ⊆ exceptional)
  linarith

omit [DecidableEq Y] in
theorem exists_good_at_most_mean (μ err : Y → ℝ) (hμ : ∀ y, 0 ≤ μ y)
    (he : ∀ y, 0 ≤ err y) (S : Finset Y) (c : ℝ) (hc : 0 < c)
    (hS : c ≤ mass μ S) :
    ∃ y ∈ S, err y ≤ (∑ y, μ y * err y) / c := by
  have hne : S.Nonempty := by
    by_contra! hn
    subst S
    simp [mass] at hS
    linarith
  obtain ⟨y, hy, hmin⟩ := exists_min_image S err hne
  refine ⟨y, hy, (le_div_iff₀ hc).mpr ?_⟩
  calc
    err y * c ≤ err y * mass μ S := mul_le_mul_of_nonneg_left hS (he y)
    _ = ∑ x ∈ S, err y * μ x := by unfold mass; rw [mul_sum]
    _ ≤ ∑ x ∈ S, μ x * err x := by
      exact sum_le_sum fun x hx => by
        rw [mul_comm (err y)]
        exact mul_le_mul_of_nonneg_left (hmin x hx) (hμ x)
    _ ≤ ∑ x, μ x * err x :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => mul_nonneg (hμ x) (he x))

omit [DecidableEq Y] in
theorem detecting_component (μ d err : Y → ℝ) (hμ : ∀ y, 0 ≤ μ y)
    (hsum : ∑ y, μ y = 1) (hd : ∀ y, d y ≤ 4) (he : ∀ y, 0 ≤ err y)
    (ζ : ℝ) (hζ : ζ ≤ 1 / 64) (havg : 1 / 4 - ζ ≤ ∑ y, μ y * d y)
    (exceptional : Finset Y) (hE : mass μ exceptional ≤ 1 / 128) :
    ∃ y ∉ exceptional, 1 / 8 ≤ d y ∧ err y ≤ 64 * ∑ y, μ y * err y := by
  classical
  have ha := weighted_detecting_nonexceptional μ d hμ hsum hd ζ havg exceptional
  have hc : (1 / 64 : ℝ) ≤ mass μ (detecting d \ exceptional) := by linarith
  obtain ⟨y, hy, herr⟩ := exists_good_at_most_mean μ err hμ he _ (1 / 64) (by norm_num) hc
  have hh := mem_sdiff.mp hy
  refine ⟨y, hh.2, (mem_filter.mp hh.1).2, ?_⟩
  linarith

end Papers.LowTotalDegree.BCSHalting.DetectingComponent
