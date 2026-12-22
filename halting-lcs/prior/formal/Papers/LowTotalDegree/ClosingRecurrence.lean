module

public import Papers.LowTotalDegree.Closing
import Mathlib.Tactic

/-! Combine the numeric budgets with the one-step estimates for the closing comparison. -/

@[expose] public section

namespace Papers.LowTotalDegree.Joint

open Finset Real

/-- If the operator recurrences hold on the actual checked iterates, this is the mass and
energy bound required for the restoration step. -/
theorem closing_recursions {A β η Y : ℝ} (hA : 1 ≤ A) (hη : 0 ≤ η) (hβ : β ≤ η)
    (m e : ℕ → ℝ) (r : ℕ) (hrA : 32 * A ≤ r) (hr : (32 : ℝ) ≤ r)
    (he0 : 0 ≤ e 0) (he0' : e 0 ≤ 5 * ((1 / 2 ^ 10 : ℝ) / A))
    (hm0 : 1 - m 0 ≤ r * β)
    (hm : ∀ j, m j - m (j + 1) ≤ e j + 2 * β)
    (he : ∀ j, e (j + 1) ≤ (1 - 1 / (2 * A)) * e j + 18 * A * η)
    (hY : Y = (1 - 1 / 128) * m r) (hmr : m r ≤ 1)
    (hb : r * η ≤ 136 / (2 ^ 32 * A ^ 3))
    (hb' : r * η ≤ (1 / 2 ^ 14) * ((1 / 2 ^ 10 : ℝ) / A) / A ^ 2) :
    (11 / 12 : ℝ) ≤ Y ∧ e r ≤ (1 / 2 ^ 12) * ((1 / 2 ^ 10 : ℝ) / A) := by
  have hIter := energy_iterate hA hη e he he0
  have htel (j : ℕ) : m 0 - m j ≤ (∑ i ∈ range j, e i) + 2 * j * β := by
    induction j with
    | zero => simp
    | succ r ih =>
      rw [sum_range_succ, Nat.cast_succ]
      linarith only [ih, hm r]
  have hMass : 1 - Y ≤ 1 / 128 + 3 * (r * β) + ∑ j ∈ range r, e j := by
    rw [hY]
    linarith only [htel r, hm0, hmr]
  have hSum : ∑ j ∈ range r, e j ≤ 2 * A * e 0 + 36 * A ^ 2 * (r * η) := by
    simpa only [mul_assoc] using hIter.2 r
  have hmLoss := mass_loss_lt hA
    (mul_le_mul_of_nonneg_left hβ (Nat.cast_nonneg r)) hMass hSum he0' hb
  exact ⟨by linarith, er_le hA (by positivity) he0 (rho_pow_le hA hrA)
    (hIter.1 r) he0' hr hη hb'⟩

end Papers.LowTotalDegree.Joint
