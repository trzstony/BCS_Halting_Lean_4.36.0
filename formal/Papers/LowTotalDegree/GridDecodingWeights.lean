module

public import Papers.LowTotalDegree.GridDecode
import Mathlib.Tactic

/-! Robust decoding with the raw, not renormalized, weights of a table outcome. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Finset Function
open scoped BigOperators

variable {F S : Type} [Fintype F] [Nonempty F] {m : ℕ}

/-- The same robust decoder estimate holds for any common finite mass of
Alice's conditional answers. No conditioned strategy is required. -/
theorem grid_decode_weighted (hm : 0 < m) (C : Finset (F → S)) (hC : C.Nonempty)
    (base : F) (w : Fin m → Point m F → C → ℝ) (hw : ∀ i q g, 0 ≤ w i q g)
    (μ : ℝ) (hμ : 0 ≤ μ) (ht : ∀ i q, ∑ g, w i q g = μ)
    (f h : Point m F → S) {R : ℝ} (hR : 0 ≤ R)
    (hdecode : distance h f ≤ R * axisCodeDistance C hC f) :
    axisEvaluationError C base w h ≤ (1 + R) * axisEvaluationError C base w f := by
  rcases hμ.eq_or_lt with h0 | h0
  · have hw0 (i : Fin m) (q : Point m F) (g : C) : w i q g = 0 := by
      have hle := single_le_sum (f := w i q) (fun g _ => hw i q g) (mem_univ g)
      rw [ht, ← h0] at hle
      exact le_antisymm hle (hw i q g)
    simp [axisEvaluationError, hw0]
  · let p i q g := w i q g / μ
    have hp (i : Fin m) (q : Point m F) (g : C) : 0 ≤ p i q g := div_nonneg (hw i q g) hμ
    have hp₁ (i : Fin m) (q : Point m F) : ∑ g, p i q g = 1 := by
      simp only [p, ← sum_div, ht, div_self h0.ne']
    have hw' (i : Fin m) (q : Point m F) (g : C) : w i q g = μ * p i q g := by
      dsimp [p]; field_simp
    have hmass (a : Point m F → S) :
        axisEvaluationError C base w a = μ * axisEvaluationError C base p a := by
      unfold axisEvaluationError
      simp only [hw', mul_expect, mul_sum, mul_assoc]
    rw [hmass h, hmass f, mul_left_comm (1 + R) μ]
    exact mul_le_mul_of_nonneg_left
      (axis_decoded_error_robust hm C hC base p hp hp₁ f h hR hdecode) hμ

end Papers.LowTotalDegree.Grid
