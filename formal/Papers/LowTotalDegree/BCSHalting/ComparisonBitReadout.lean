module

public import Papers.LowTotalDegree.BCSHalting.ProjectiveLegalRows
public import Papers.LowTotalDegree.BCSHalting.ComparisonRowMoments
import Mathlib.Tactic

/-! The comparison correlation is exactly one minus twice the mismatch
probability, before any projectivity or parity assumptions. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.ProjectiveLegalRows

open QuantumParallelRepetition ComparisonOperatorCauchy
open scoped ComplexOrder Kronecker

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable {G : Game X Y A B}

def signBit (b : Bool) : ℝ := if b then -1 else 1

theorem signBit_mul (a b : Bool) :
    signBit a * signBit b = 1 - 2 * (if a = b then 0 else 1) := by
  cases a <;> cases b <;> norm_num [signBit]

theorem expect_observe_kronecker (S : Strategy G) (x : X) (y : Y)
    (f : A → ℝ) (g : B → ℝ) :
    expect S.state
      (observe (S.aliceMeasurement x) (fun a => (f a : ℂ)) ⊗ₖ
        observe (S.bobMeasurement y) (fun b => (g b : ℂ))) =
      ∑ a, ∑ b, (f a * g b) * S.outcomeProbability x y a b := by
  let E (a : A) (b : B) := S.jointEffect x y a b
  have he :
      (observe (S.aliceMeasurement x) (fun a => (f a : ℂ)) ⊗ₖ
        observe (S.bobMeasurement y) (fun b => (g b : ℂ))) =
      ∑ a, ∑ b, (f a * g b) • E a b := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp only [observe, E, Strategy.jointEffect, Matrix.kronecker_apply, Matrix.sum_apply,
      Matrix.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_mul]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [he]
  simp only [expect, E, Strategy.outcomeProbability, Matrix.mul_sum, Matrix.trace_sum,
    Complex.re_sum, Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- The exact scalar score used as u in the comparison proof. -/
theorem expect_sign_eq_one_sub_twice_mismatch (S : Strategy G) (x : X) (y : Y)
    (f : A → Bool) (g : B → Bool) :
    expect S.state
      (observe (S.aliceMeasurement x) (fun a => (signBit (f a) : ℂ)) ⊗ₖ
        observe (S.bobMeasurement y) (fun b => (signBit (g b) : ℂ))) =
      1 - 2 * ∑ a, ∑ b, if f a = g b then 0 else S.outcomeProbability x y a b := by
  rw [expect_observe_kronecker]
  have he (a b) :
      (signBit (f a) * signBit (g b)) * S.outcomeProbability x y a b =
        S.outcomeProbability x y a b -
          2 * (if f a = g b then 0 else S.outcomeProbability x y a b) := by
    rw [signBit_mul]
    split <;> ring
  simp only [he, Finset.sum_sub_distrib, ← Finset.mul_sum, S.outcomeProbability_normalized]

end Papers.LowTotalDegree.BCSHalting.ProjectiveLegalRows
