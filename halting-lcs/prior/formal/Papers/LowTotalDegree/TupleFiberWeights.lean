module

public import Papers.LowTotalDegree.TupleComparisonVectors
import Mathlib.Tactic

/-! Turn the seed-fiber experiment with an independent uniform point into
one finite weighted experiment for the L² triangle. Neither a normalization
assumption about an empty fiber nor a hidden seed is needed. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset DiagonalSampling

variable {U X Z : Type} [Fintype U] [Fintype Z]

/-- The flattened uniform seed, conditional new seed, independent uniform point law. -/
noncomputable def seededPointWeight (L : U → X) (j : U × U × Z) : ℝ := by
  classical
  exact if L j.2.1 = L j.1 then
    ((Fintype.card U : ℝ) * ((seedFiber L (L j.1)).card : ℝ) * Fintype.card Z)⁻¹ else 0

theorem seededPointWeight_nonneg (L : U → X) (j : U × U × Z) :
    0 ≤ seededPointWeight L j := by
  classical
  unfold seededPointWeight
  split_ifs <;> positivity

/-- Look at a function of the full experiment, in the natural order of draws. -/
noncomputable def seedPointExpect (L : U → X) (f : U → U → Z → ℝ) : ℝ :=
  avg univ (fun u => avg (seedFiber L (L u)) (fun v => avg univ (f u v)))

theorem seedPointExpect_weight (L : U → X) (f : U → U → Z → ℝ) :
    seedPointExpect L f = ∑ j : U × U × Z, seededPointWeight L j * f j.1 j.2.1 j.2.2 := by
  classical
  unfold seedPointExpect avg
  rw [Fintype.sum_prod_type, Finset.sum_div]
  simp only [card_univ]
  refine sum_congr rfl fun u _ => ?_
  have he : (seedFiber L (L u)) = univ.filter (fun v => L v = L u) := by
    ext v
    simp [mem_seedFiber_iff]
  rw [Fintype.sum_prod_type, div_div, Finset.sum_div, he, sum_filter]
  refine sum_congr rfl fun v _ => ?_
  by_cases h : L v = L u
  · simp only [h, ite_true]
    rw [div_div, Finset.sum_div]
    refine sum_congr rfl fun z _ => ?_
    simp only [seededPointWeight, h, ite_true, div_eq_mul_inv, mul_inv_rev]
    rw [← he]
    ring
  · simp only [h, ite_false]
    refine (sum_eq_zero fun z _ => ?_).symm
    simp [seededPointWeight, h]

/-- A function ignoring the independent copied seed has exactly the original
uniform seed-point marginal. -/
theorem seedPointExpect_ignore_copy (L : U → X) (f : U → Z → ℝ) :
    seedPointExpect L (fun u _ z => f u z) = avg univ (fun u => avg univ (f u)) := by
  unfold seedPointExpect
  refine congrArg (avg (univ : Finset U)) (funext fun u => ?_)
  exact avg_const ⟨u, seed_mem_fiber L u⟩ _

/-- Conditioning on the point first leaves the same seed-fiber experiment. -/
theorem seedPointExpect_point_first (L : U → X) (f : U → U → Z → ℝ) :
    seedPointExpect L f =
      avg univ (fun z => avg univ (fun u => avg (seedFiber L (L u)) (fun v => f u v z))) := by
  unfold seedPointExpect
  simp_rw [avg_swap (t := (univ : Finset Z))]

/-- Linearity under an overall scalar, including zero weights. -/
theorem seedPointExpect_scale (L : U → X) (c : ℝ) (f : U → U → Z → ℝ) :
    seedPointExpect L (fun u v z => c * f u v z) = c * seedPointExpect L f := by
  simp only [seedPointExpect, avg_scale]

end Papers.LowTotalDegree.Tuple
