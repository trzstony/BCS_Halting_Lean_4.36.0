module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! The random interpolation kernel for the clause and inner curves in
the projection-game reduction. Distinct parameters, not distinct points,
are necessary, so the kernel also handles repeated literals. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPCurves

open Polynomial Finset
open scoped BigOperators

variable {F I : Type} [Field F] {p : ℕ}

def curve (nodes : Fin p → F) (points : Fin p → I → F) (noise : I → F)
    (j : I) : F[X] :=
  Lagrange.interpolate univ nodes (fun i => points i j) +
    C (noise j) * Lagrange.nodal univ nodes

def point (nodes : Fin p → F) (points : Fin p → I → F) (noise : I → F)
    (t : F) : I → F :=
  fun j => (curve nodes points noise j).eval t

theorem point_at_node (nodes : Fin p → F) (hNodes : Function.Injective nodes)
    (points : Fin p → I → F) (noise : I → F) (i : Fin p) :
    point nodes points noise (nodes i) = points i := by
  funext j
  change (curve nodes points noise j).eval (nodes i) = _
  rw [curve, eval_add, eval_mul, eval_C, Lagrange.eval_nodal_at_node (mem_univ i),
    mul_zero, add_zero]
  exact Lagrange.eval_interpolate_at_node _ hNodes.injOn (mem_univ i)

theorem degree_curve_le (nodes : Fin p → F) (hNodes : Function.Injective nodes)
    (points : Fin p → I → F) (noise : I → F) (j : I) :
    (curve nodes points noise j).degree ≤ p := by
  unfold curve
  refine (degree_add_le _ _).trans (max_le ?_ ?_)
  · simpa only [card_univ, Fintype.card_fin] using
      (Lagrange.degree_interpolate_lt (s := (univ : Finset (Fin p)))
        (fun i => points i j) hNodes.injOn).le
  · have hN : (Lagrange.nodal univ nodes).degree ≤ (p : WithBot ℕ) := by
      rw [Lagrange.degree_nodal, card_univ, Fintype.card_fin]
    simpa only [zero_add] using
      degree_mul_le_of_le (p := C (noise j)) degree_C_le hN

/-- Away from a forced parameter, evaluation is an affine bijection of
the noise vectors. Uniformity holds separately for every fixed parameter
and every prescribed tuple of points. -/
def pointEquiv (nodes : Fin p → F) (points : Fin p → I → F) (t : F)
    (ht : ∀ i, t ≠ nodes i) : (I → F) ≃ (I → F) := by
  let q := (Lagrange.nodal univ nodes).eval t
  have hq : q ≠ 0 := Lagrange.eval_nodal_not_at_node fun i _ => ht i
  let a (j : I) := (Lagrange.interpolate univ nodes fun i => points i j).eval t
  have hp (w : I → F) (j : I) : point nodes points w t j = a j + w j * q := by
    unfold point curve
    rw [eval_add, eval_mul, eval_C]
  refine ⟨fun w => point nodes points w t, fun z j => (z j - a j) / q, ?_, ?_⟩
  · intro w
    funext j
    simp only [hp, add_sub_cancel_left, mul_div_cancel_right₀ _ hq]
  · intro z
    funext j
    change point nodes points (fun k => (z k - a k) / q) t j = z j
    rw [hp, div_mul_cancel₀ _ hq]
    ring

@[simp] theorem pointEquiv_apply (nodes : Fin p → F) (points : Fin p → I → F) (t : F)
    (ht : ∀ i, t ≠ nodes i) (w : I → F) :
    pointEquiv nodes points t ht w = point nodes points w t := rfl

/-- Exact conditional marginal law used in both applications of the
line theorem; no probabilistic distance or approximate uniformity. -/
theorem expect_point [Fintype F] [Fintype I] [DecidableEq I] (nodes : Fin p → F)
    (points : Fin p → I → F) (t : F) (ht : ∀ i, t ≠ nodes i) (f : (I → F) → ℝ) :
    (𝔼 w : I → F, f (point nodes points w t)) = 𝔼 z : I → F, f z := by
  simp only [Fintype.expect_eq_sum_div_card]
  congr 1
  exact Fintype.sum_equiv (pointEquiv nodes points t ht) _ _ fun _ => rfl

/-- Uniform parameter support after removing the forced nodes. -/
def outside [Fintype F] [DecidableEq F] (nodes : Fin p → F) : Finset F :=
  univ \ univ.image nodes

omit [Field F] in
theorem mem_outside [Fintype F] [DecidableEq F] (nodes : Fin p → F) (t : F) :
    t ∈ outside nodes ↔ ∀ i, t ≠ nodes i := by
  simp only [outside, mem_sdiff, mem_univ, true_and, mem_image, true_and, not_exists, ne_comm]

omit [Field F] in
theorem card_outside [Fintype F] [DecidableEq F] (nodes : Fin p → F)
    (hNodes : Function.Injective nodes) :
    (outside nodes).card = Fintype.card F - p := by
  rw [outside, card_sdiff_of_subset (subset_univ _), card_image_of_injective _ hNodes,
    card_univ, card_univ, Fintype.card_fin]

/-- Sampling the parameter uniformly outside the forced nodes and then
the noise vector gives a literally uniform point marginal. -/
theorem expect_outside_point [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I]
    (nodes : Fin p → F) (hNodes : Function.Injective nodes) (hRoom : p < Fintype.card F)
    (points : Fin p → I → F) (f : (I → F) → ℝ) :
    (𝔼 t ∈ outside nodes, 𝔼 w : I → F, f (point nodes points w t)) = 𝔼 z : I → F, f z := by
  have hne : (outside nodes).Nonempty :=
    card_pos.mp (by rw [card_outside nodes hNodes]; exact Nat.sub_pos_of_lt hRoom)
  calc
    _ = 𝔼 _t ∈ outside nodes, 𝔼 z : I → F, f z := by
      apply Finset.expect_congr rfl
      intro t ht
      exact expect_point nodes points t ((mem_outside nodes t).mp ht) f
    _ = _ := Finset.expect_const hne _

end Papers.LowTotalDegree.ProjectionPCPCurves
