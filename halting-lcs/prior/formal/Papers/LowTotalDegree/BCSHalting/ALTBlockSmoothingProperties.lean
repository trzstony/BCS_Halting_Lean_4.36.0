module

public import Papers.LowTotalDegree.BCSHalting.ALTFiniteExpandingPartition
public import Papers.LowTotalDegree.BCSHalting.ALTMatrixSmoothing
import Mathlib.Tactic

/-! The actual lazy smoothing powers reduce the same rectangular
spaces as the corrected coordinate tuple and preserve the coordinate trace.
This is the structural part of the scalar-diagonal lift. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTBlockSmoothingProperties

open Matrix Round ALTFiniteExpandingPartition ALTMatrixSmoothing
open scoped ComplexOrder

variable {d k : Type} [Fintype d] [DecidableEq d] [Fintype k]
local notation "M" => Matrix d d ℂ

theorem conjMap_left_reduce (u : unitary M) (p X : M) (h : (u : M) * p = p * (u : M)) :
    conjMap u (p * X) = p * conjMap u X := by
  simp only [conjMap_apply]
  rw [← Matrix.mul_assoc (u : M) p X, h]
  simp only [Matrix.mul_assoc]

theorem conjMap_right_reduce (u : unitary M) (p X : M)
    (h : (u : M)ᴴ * p = p * (u : M)ᴴ) :
    conjMap u (X * p) = conjMap u X * p := by
  simp only [conjMap_apply, Matrix.mul_assoc]
  rw [← h]

theorem star_reduces (u : unitary M) (p : M) (hp : p.IsHermitian)
    (h : (u : M) * p = p * (u : M)) :
    ((star u : unitary M) : M) * p = p * ((star u : unitary M) : M) := by
  rw [Unitary.coe_star]
  change (u : M)ᴴ * p = p * (u : M)ᴴ
  simpa only [Matrix.conjTranspose_mul, hp.eq] using (congrArg Matrix.conjTranspose h).symm

theorem transition_left_reduce (U : k → unitary M) (p X : M) (hp : p.IsHermitian)
    (hU : ∀ j, (U j : M) * p = p * (U j : M)) :
    transition U (p * X) = p * transition U X := by
  simp only [transition_apply, Matrix.mul_add, mul_smul_comm, Matrix.mul_sum]
  simp_rw [conjMap_left_reduce _ _ _ (hU _),
    conjMap_left_reduce _ _ _ (star_reduces _ _ hp (hU _))]

theorem transition_right_reduce (U : k → unitary M) (p X : M) (hp : p.IsHermitian)
    (hU : ∀ j, (U j : M) * p = p * (U j : M)) :
    transition U (X * p) = transition U X * p := by
  have h1 (j : k) : (U j : M)ᴴ * p = p * (U j : M)ᴴ := star_reduces (U j) p hp (hU j)
  have h2 (j : k) : ((star (U j) : unitary M) : M)ᴴ * p =
      p * ((star (U j) : unitary M) : M)ᴴ := by
    change star ((star (U j) : unitary M) : M) * p =
      p * star ((star (U j) : unitary M) : M)
    rw [← Unitary.coe_star, star_star]
    exact hU j
  simp only [transition_apply, Matrix.add_mul, smul_mul_assoc, Matrix.sum_mul]
  simp_rw [conjMap_right_reduce _ _ _ (h1 _), conjMap_right_reduce _ _ _ (h2 _)]

theorem power_left_reduce (U : k → unitary M) (p : M) (hp : p.IsHermitian)
    (hU : ∀ j, (U j : M) * p = p * (U j : M)) (N : ℕ) (X : M) :
    (transition U ^ N) (p * X) = p * (transition U ^ N) X := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, transition_left_reduce U p _ hp hU, mul_apply_eq_comp]

theorem power_right_reduce (U : k → unitary M) (p : M) (hp : p.IsHermitian)
    (hU : ∀ j, (U j : M) * p = p * (U j : M)) (N : ℕ) (X : M) :
    (transition U ^ N) (X * p) = (transition U ^ N) X * p := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, transition_right_reduce U p _ hp hU, mul_apply_eq_comp]

theorem exact_rectangle_power (U : k → unitary M) (gap edit : ℝ)
    (D : ExpandingPartition U gap edit) (N : ℕ) (i j : Fin D.kept ⊕ Fin D.discarded) (X : M) :
    (transition D.units ^ N) (D.block i * X * D.block j) =
      D.block i * (transition D.units ^ N) X * D.block j := by
  rw [power_right_reduce D.units _ (D.block_projection j).1 (fun l => D.reduce l j),
    power_left_reduce D.units _ (D.block_projection i).1 (fun l => D.reduce l i)]

end Papers.LowTotalDegree.BCSHalting.ALTBlockSmoothingProperties
