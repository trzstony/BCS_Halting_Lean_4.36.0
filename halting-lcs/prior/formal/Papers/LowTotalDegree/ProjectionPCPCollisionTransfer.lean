module

public import Papers.LowTotalDegree.ProjectionPCPCurveRoot
import Mathlib.Tactic

/-! Lift evaluation mismatches to polynomial mismatches for an answer
law independent of the tested parameter. This is the finite comparison
used after the alternating measurement chain. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPCollisionTransfer

open Finset Polynomial ProjectionPCPCurves ProjectionPCPCurveRoot
open scoped BigOperators

variable {F : Type} [Field F] [DecidableEq F]

def evalMismatch (s : Finset F) (P Q : F[X]) : ℝ :=
  𝔼 t ∈ s, if P.eval t ≠ Q.eval t then 1 else 0

theorem evalMismatch_nonneg (s : Finset F) (P Q : F[X]) : 0 ≤ evalMismatch s P Q := by
  unfold evalMismatch
  exact Finset.expect_nonneg fun t _ => by split <;> positivity

theorem evalMismatch_half (s : Finset F) (hn : s.Nonempty) (P Q : F[X]) (d : ℕ)
    (hne : P ≠ Q) (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d) (hs : 2 * d ≤ s.card) :
    1 / 2 ≤ evalMismatch s P Q := by
  have h := card_twice_eval_disagreements_ge s P Q d hne hP hQ hs
  have hc : (s.card : ℝ) ≤ 2 * ((s.filter fun t => P.eval t ≠ Q.eval t).card : ℝ) := by
    exact_mod_cast h
  rw [evalMismatch, Finset.expect_eq_sum_div_card, Finset.sum_boole]
  exact (le_div_iff₀ (by exact_mod_cast hn.card_pos)).2 (by linarith only [hc])

theorem transfer_eval_mismatches {A B : Type} [Fintype A] [Fintype B]
    (s : Finset F) (hn : s.Nonempty) (P : A → F[X]) (Q : B → F[X]) (d : ℕ)
    (hP : ∀ a, (P a).natDegree ≤ d) (hQ : ∀ b, (Q b).natDegree ≤ d) (hs : 2 * d ≤ s.card)
    (law : A → B → ℝ) (hlaw : ∀ a b, 0 ≤ law a b) :
    (∑ a, ∑ b, if P a ≠ Q b then law a b else 0) ≤
      2 * (∑ a, ∑ b, law a b * evalMismatch s (P a) (Q b)) := by
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  by_cases he : P a = Q b
  · rw [ite_eq_right (not_not_intro he)]
    exact mul_nonneg (by norm_num) (mul_nonneg (hlaw a b) (evalMismatch_nonneg s _ _))
  · rw [ite_eq_left he]
    have h := mul_le_mul_of_nonneg_left
      (evalMismatch_half s hn _ _ d he (hP a) (hQ b) hs) (hlaw a b)
    linarith only [h]

end Papers.LowTotalDegree.ProjectionPCPCollisionTransfer
