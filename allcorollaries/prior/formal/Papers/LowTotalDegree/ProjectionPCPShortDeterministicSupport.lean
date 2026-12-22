module

public import Papers.LowTotalDegree.ProjectionPCPShortExplicitPerfect
import Mathlib.Tactic

/-! Deterministic perfect play is exactly perfect acceptance on each
positive-weight visible pair. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPShortDeterministicSupport

open Matrix Finset QuantumParallelRepetition ProjectionPCPShortExplicitPerfect
open scoped BigOperators ComplexOrder Kronecker

variable {A B Y Z : Type} [Fintype A] [Fintype B] [Fintype Y] [Fintype Z]

theorem local_score (G : Game Y Z A B) (a : Y → A) (b : Z → B) (x : Y) (y : Z) :
    (∑ u : A, ∑ v : B, if G.predicate x y u v = true then
      (deterministic G a b).outcomeProbability x y u v else 0) =
      if G.predicate x y (a x) (b y) = true then 1 else 0 := by
  classical
  have oneScore : (deterministic G a b).outcomeProbability x y (a x) (b y) = 1 := by
    simp only [Strategy.outcomeProbability, Strategy.jointEffect, deterministic, unitPOVM,
      ite_true, Matrix.one_kronecker_one]
    change ((1 : Matrix (Unit × Unit) (Unit × Unit) ℂ) * 1).trace.re = 1
    rw [Matrix.one_mul, Matrix.trace_one, Fintype.card_prod]
    norm_num
  have zeroScore (u : A) (v : B) (hz : u ≠ a x ∨ v ≠ b y) :
      (deterministic G a b).outcomeProbability x y u v = 0 := by
    rcases hz with hu | hv
    · simp only [Strategy.outcomeProbability, Strategy.jointEffect, deterministic, unitPOVM,
        ite_eq_right hu, Matrix.zero_kronecker]
      change ((1 : Matrix (Unit × Unit) (Unit × Unit) ℂ) * 0).trace.re = 0
      rw [Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
    · simp only [Strategy.outcomeProbability, Strategy.jointEffect, deterministic, unitPOVM,
        ite_eq_right hv, Matrix.kronecker_zero]
      change ((1 : Matrix (Unit × Unit) (Unit × Unit) ℂ) * 0).trace.re = 0
      rw [Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
  rw [sum_eq_single (a x)]
  · rw [sum_eq_single (b y)]
    · simp only [oneScore]
    · intro v _ hv
      simp only [zeroScore _ _ (Or.inr hv), ite_self]
    · simp
  · intro u _ hu
    simp only [zeroScore _ _ (Or.inl hu), ite_self, sum_const_zero]
  · simp

theorem predicate_of_perfect (G : Game Y Z A B) (a : Y → A) (b : Z → B)
    (hwin : (deterministic G a b).winProbability = 1) :
    ∀ x y, 0 < G.questionWeight x y → G.predicate x y (a x) (b y) = true := by
  classical
  unfold Strategy.winProbability at hwin
  simp_rw [local_score G a b] at hwin
  let loss (x : Y) (y : Z) :=
    G.questionWeight x y * (1 - if G.predicate x y (a x) (b y) = true then 1 else 0)
  have hl (x y) : 0 ≤ loss x y := by
    unfold loss
    apply mul_nonneg (G.weight_nonneg x y)
    split <;> norm_num
  have hz : (∑ x, ∑ y, loss x y) = 0 := by
    simp only [loss, mul_sub, mul_one, sum_sub_distrib, G.weight_normalized, hwin, sub_self]
  intro x y hw
  have hzx : (∑ z, loss x z) = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun _ _ => sum_nonneg fun _ _ => hl _ _)).mp hz x (mem_univ x)
  have hzxy : loss x y = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun _ _ => hl x _)).mp hzx y (mem_univ y)
  by_contra hbad
  simp [loss, hbad, hw.ne'] at hzxy

end Papers.LowTotalDegree.ProjectionPCPShortDeterministicSupport
