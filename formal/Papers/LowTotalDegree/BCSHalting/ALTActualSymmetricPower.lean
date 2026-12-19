module

public import Papers.LowTotalDegree.BCSHalting.ALTMatrixSmoothing
import Mathlib.Tactic

/-! Finite trace self-adjointness of the actual smoothing powers. This
avoids changing the Frobenius coordinate model in the rectangular
spectral reconstruction. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTActualSymmetricPower

open Matrix ALTMatrixSmoothing
open scoped ComplexOrder

variable {d k : Type} [Fintype d] [DecidableEq d] [Fintype k]
local notation "M" => Matrix d d ℂ

def traceInner (A B : M) : ℂ := (Aᴴ * B).trace

theorem conj_adjoint_pair (u : unitary M) (A B : M) :
    traceInner A (conjMap u B) = traceInner (conjMap (star u) A) B := by
  simp only [traceInner, conjMap_apply, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  have h : ((star u : unitary M) : M) = (u : M)ᴴ := Unitary.coe_star
  rw [h, Matrix.conjTranspose_conjTranspose]
  rw [← Matrix.mul_assoc Aᴴ ((u : M) * B), Matrix.trace_mul_comm _ (u : M)ᴴ]
  simp only [Matrix.mul_assoc]

theorem transition_trace_symmetric (U : k → unitary M) (A B : M) :
    traceInner A (transition U B) = traceInner (transition U A) B := by
  rw [transition_apply, transition_apply]
  simp only [traceInner, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_trivial,
    Matrix.conjTranspose_sum, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul,
    mul_smul_comm, smul_mul_assoc, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sum]
  simp_rw [show ∀ a b : M, (aᴴ * b).trace = traceInner a b from fun _ _ => rfl,
    conj_adjoint_pair, star_star]
  have h (j : k) :
      traceInner (conjMap (star (U j)) A) B + traceInner (conjMap (U j) A) B =
        traceInner (conjMap (U j) A) B + traceInner (conjMap (star (U j)) A) B := add_comm _ _
  simp_rw [h]

theorem smoothing_trace_symmetric (U : k → unitary M) (N : ℕ) (A B : M) :
    traceInner A ((transition U ^ N) B) = traceInner ((transition U ^ N) A) B := by
  induction N generalizing A B with
  | zero => rfl
  | succ N ih =>
    conv_lhs => rw [pow_succ', mul_apply_eq_comp]
    rw [transition_trace_symmetric, ih, ← mul_apply_eq_comp, ← pow_succ]

end Papers.LowTotalDegree.BCSHalting.ALTActualSymmetricPower
