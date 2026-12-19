module

public import Papers.LowTotalDegree.GridFineSlotLaw
import Mathlib.Tactic

/-! Identify the reweighted norm's ideal right-hand side on the actual
fine outcome law, without replacing that law by a common block. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset RevisedTensor
open scoped BigOperators MatrixOrder ComplexOrder

variable {A N H B : Type} [Fintype A] [Fintype N] [Fintype H] [Fintype B]

open scoped Classical in
/-- Two commuting slot projections retain exactly their intersection as
fine events. Summing over the wrong first label counts each fine outcome
at most once, even for repeated question points. -/
theorem grid_joint_fine_norm
    (V : Matrix H N ℂ) (U : Matrix N B ℂ) (u : N → ℂ) (w : ℝ)
    (hw : U * Uᴴ = (w : ℂ) • vecMulVec u (star u))
    (x z : H → A) (a b : A) :
    (∑ c, if c ≠ a then
      rectSquare (symbolProjector x c * (symbolProjector z b * V * U)) else 0) =
      w * ∑ j, if z j = b ∧ x j ≠ a then Complex.normSq ((V *ᵥ u) j) else 0 := by
  let μ j := Complex.normSq ((V *ᵥ u) j)
  have he (c : A) : symbolProjector x c * symbolProjector z b =
      symbolProjector (fun j => z j = b ∧ x j = c) True := by
    simp only [symbolProjector, Matrix.diagonal_mul_diagonal]
    congr 1
    funext j
    by_cases hz : z j = b <;> by_cases hx : x j = c <;> simp [hz, hx]
  have hm (c : A) : rectSquare (symbolProjector x c * (symbolProjector z b * V * U)) =
      w * ∑ j, if z j = b ∧ x j = c then μ j else 0 := by
    let F := symbolProjector (fun j => z j = b ∧ x j = c) True
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, he]
    change rectSquare (F * V * U) = _
    rw [grid_slot_projected_column_probability V (symbolProjector_hermitian _ _)
      (symbolProjector_idempotent _ _) U u w hw,
      ← grid_fine_symbol_probability]
    simp only [eq_iff_iff, iff_true, μ]
  simp only [hm, mul_sum]
  have hr (c : A) : (if c ≠ a then ∑ j, w * (if z j = b ∧ x j = c then μ j else 0) else 0) =
      ∑ j, if z j = b ∧ x j = c ∧ c ≠ a then w * μ j else 0 := by
    by_cases hc : c ≠ a <;> simp [hc, mul_ite]
  have hr' : (∑ c, if c ≠ a then ∑ j, w * (if z j = b ∧ x j = c then μ j else 0) else 0) =
      ∑ c, ∑ j, if z j = b ∧ x j = c ∧ c ≠ a then w * μ j else 0 :=
    sum_congr rfl fun c _ => hr c
  rw [hr']
  simp only [mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single (x j)]
  · simp [μ]
  · intro c _ hc; simp [Ne.symm hc]
  · simp

end Papers.LowTotalDegree.Grid
