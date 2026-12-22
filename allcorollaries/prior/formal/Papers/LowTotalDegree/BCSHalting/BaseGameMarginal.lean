module

public import Papers.LowTotalDegree.BCSHalting.BaseGameCompleteness
public import Papers.LowTotalDegree.BCSHalting.OutcomeRelabel
import Mathlib.Tactic

/-! Exact local marginals of the projective base-game strategy. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.BaseGame.OperatorSolution

open BaseSpectral QuantumParallelRepetition
open scoped BigOperators ComplexOrder

variable {X V : Type} [Fintype V] [DecidableEq V] {D : Layout X V} {m : ℕ}
  (S : OperatorSolution D m)

theorem active_effect_mul (x : X) {j : V} (hj : j ∈ D.support x) (a : V → Bool)
    (b : Bool) :
    (S.variablePOVM j).effect b * (S.rowPOVM x).effect a =
      if a j = b then (S.rowPOVM x).effect a else 0 := by
  by_cases he : a j = b
  · rw [ite_eq_left he]
    change bitEffect (S.reflection j) b * (S.rowPOVM x).effect a = _
    rw [bitEffect, smul_mul_assoc, add_mul, one_mul, smul_mul_assoc, S.row_eigen_active x hj,
      he, smul_smul]
    cases b <;> simp [sign] <;> module
  · rw [ite_eq_right he]
    exact PerfectIncidence.mul_eq_zero_of_eigenvalue_ne _ _ _ (sign_ne (Ne.symm he))
      (bitEffect_eigen_right _ (S.involutive j) b) (S.row_eigen_active x hj a)

/-- Grouping the row answer by any active bit exactly recovers Bob's bit
measurement, on the entire original Hilbert space. -/
theorem active_marginal_effect (x : X) {j : V} (hj : j ∈ D.support x) (b : Bool) :
    (OutcomeRelabel.pushPOVM (S.rowPOVM x) (fun a => a j)).effect b =
      (S.variablePOVM j).effect b := by
  unfold OutcomeRelabel.pushPOVM
  dsimp only
  rw [Finset.sum_filter]
  calc
    _ = ∑ a, (S.variablePOVM j).effect b * (S.rowPOVM x).effect a := by
      apply Finset.sum_congr rfl
      intro a _
      rw [S.active_effect_mul x hj a b]
      by_cases h : a j = b <;> simp [h]
    _ = _ := by rw [← Matrix.mul_sum, (S.rowPOVM x).complete, mul_one]

theorem active_marginal (x : X) {j : V} (hj : j ∈ D.support x) :
    OutcomeRelabel.pushPOVM (S.rowPOVM x) (fun a => a j) = S.variablePOVM j := by
  cases hP : OutcomeRelabel.pushPOVM (S.rowPOVM x) (fun a => a j) with
  | mk P hPp hPc =>
    cases hQ : S.variablePOVM j with
    | mk Q hQp hQc =>
      have he : P = Q := by
        funext b
        simpa only [hP, hQ] using S.active_marginal_effect x hj b
      subst Q
      rfl

end Papers.LowTotalDegree.BCSHalting.BaseGame.OperatorSolution
