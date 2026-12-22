module

public import Papers.LowTotalDegree.GridCMSConditional
public import Papers.LowTotalDegree.GridRobustPaddingTransfer
public import Papers.LowTotalDegree.GridFreeDirectionLaw
import Mathlib.Tactic

/-! A CMS hyperplane step takes the stated robustness on the actual
free grids to the stated robustness on the complete grid. Sampling
an axis after a uniform fixed coordinate preserves the uniform axis law. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Finset Function
open scoped BigOperators

variable {D A K : Type} [DecidableEq D] [Fintype D] [Nonempty D]
  [Fintype A] [Nonempty A] [Field K] [Fintype K]

omit [Nonempty D] [Nonempty A] [Field K] [Fintype K] in
theorem axis_of_plane_slice (code : Finset (A → K)) (hcode : code.Nonempty)
    (f : (D → A) → K) (i : D) (a : A) (j : FreeDirections i) :
    axisLossAt code hcode (planeSlice f i a) j =
      𝔼 x : FreeDirections i → A,
        localCodeDistance code hcode (fun b => f (update (insertCoordinate i a x) j.val b)) := by
  unfold axisLossAt planeSlice
  simp only [Function.comp_apply, insert_update_free]

omit [Nonempty D] [Nonempty A] [Field K] [Fintype K] in
theorem plane_slice_expect_axis (code : Finset (A → K)) (hcode : code.Nonempty)
    (f : (D → A) → K) (i : D) (j : FreeDirections i) :
    (𝔼 a : A, axisLossAt code hcode (planeSlice f i a) j) =
      axisLossAt code hcode f j.val := by
  simp_rw [axis_of_plane_slice]
  unfold axisLossAt
  rw [← Finset.expect_product', Finset.univ_product_univ]
  exact Fintype.expect_equiv (splitCoordinate i).symm _ _ (fun _ => rfl)

omit [Nonempty D] [Nonempty A] [Field K] [Fintype K] in
theorem mean_plane_slice_axes (code : Finset (A → K)) (hcode : code.Nonempty)
    (f : (D → A) → K) (hD : 1 < Fintype.card D) :
    (𝔼 h : GridPlane D A, 𝔼 j : FreeDirections h.1,
      axisLossAt code hcode (planeSlice f h.1 h.2) j) = 𝔼 j : D, axisLossAt code hcode f j := by
  rw [← Finset.univ_product_univ, Finset.expect_product]
  have h (i : D) :
      (𝔼 a : A, 𝔼 j : FreeDirections i, axisLossAt code hcode (planeSlice f i a) j) =
        𝔼 j : FreeDirections i, axisLossAt code hcode f j.val := by
    rw [Finset.expect_comm]
    simp only [plane_slice_expect_axis]
  simp_rw [h]
  exact expect_freeDirections hD _

omit [Nonempty D] in
theorem plane_nearest_le_slice (C : Submodule K (A → K))
    (f : (D → A) → K) (h : GridPlane D A) (v : (FreeDirections h.1 → A) → K)
    (hv : v ∈ tensorGridSubmodule C (FreeDirections h.1)) :
    planeNearestLoss C f h ≤ distance (planeSlice f h.1 h.2) v := by
  let g (x : D → A) := v (restrictFree h.1 x)
  have hg : g ∈ planeCandidates C h := by
    apply planeCandidates_mem.mpr
    intro i x hi _
    simpa only [g, restrict_update_free h.1 x ⟨i, hi⟩] using hv ⟨i, hi⟩ (restrictFree h.1 x)
  have hCost : (𝔼 x : D → A, mismatch (f (planeProject h x)) (g (planeProject h x))) =
      distance (planeSlice f h.1 h.2) v := by
    have hFree (x : D → A) : restrictFree h.1 (update x h.1 h.2) = restrictFree h.1 x := by
      funext j
      simp only [restrictFree, update_of_ne j.property]
    simpa only [g, planeProject, hFree] using exact_plane_cost h.1 f v h.2
  have hh := Finset.inf'_le (fun u => 𝔼 x : D → A,
    mismatch (f (planeProject h x)) (u (planeProject h x))) hg
  exact hCost ▸ hh

omit [Nonempty D] in
theorem plane_nearest_le_robust (C : Submodule K (A → K)) (code : Finset (A → K))
    (hcode : code.Nonempty) (R : ℝ)
    (hRob : ∀ i : D, UniformRobustness C code hcode (FreeDirections i) R)
    (f : (D → A) → K) (h : GridPlane D A) :
    planeNearestLoss C f h ≤ R * 𝔼 j : FreeDirections h.1,
      axisLossAt code hcode (planeSlice f h.1 h.2) j := by
  obtain ⟨v, hv, hd⟩ := hRob h.1 (planeSlice f h.1 h.2)
  exact (plane_nearest_le_slice C f h v hv).trans hd

set_option linter.unusedFintypeInType false in
-- This argument enumerates the finite legal plane tables to take a minimum.
open scoped Classical in
theorem uniform_robustness_hyperplane (hm : 3 ≤ Fintype.card D)
    (C : Submodule K (A → K)) (hconst : ∀ a, (fun _ => a) ∈ C)
    (code : Finset (A → K)) (hcode : code.Nonempty)
    {d : ℕ} (hd₀ : 0 < d) (hd₁ : d ≤ Fintype.card A)
    (hCcard : ∀ f g : C, f ≠ g →
      (univ.filter (fun a => f.val a = g.val a)).card + d ≤ Fintype.card A)
    (R : ℝ) (hRob : ∀ i : D, UniformRobustness C code hcode (FreeDirections i) R) :
    UniformRobustness C code hcode D
      ((12 / ((d : ℝ) / Fintype.card A) ^ Fintype.card D) * R) := by
  intro f
  obtain ⟨v, hv, hdist⟩ := grid_cms_nearest_hyperplane hm C hconst hd₀ hd₁ hCcard f
  refine ⟨v, hv, hdist.trans ?_⟩
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← mean_plane_slice_axes code hcode f (by omega)]
  have hMean := expect_le_expect (s := (univ : Finset (GridPlane D A)))
    (fun h _ => plane_nearest_le_robust C code hcode R hRob f h)
  have hEq :=
    Finset.mul_expect (univ : Finset (GridPlane D A))
      (fun h => 𝔼 j : FreeDirections h.1, axisLossAt code hcode (planeSlice f h.1 h.2) j) R
  exact hMean.trans_eq hEq.symm

end Papers.LowTotalDegree.Grid
