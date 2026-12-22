module
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-! Quantitative power bounds off a fixed projection. -/
@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.SmoothingPowers
open Function
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem iterate_bound (T Q : H →ₗ[ℝ] H) (r : ℝ) (hr : 0 ≤ r)
    (hcomm : ∀ x, Q (T x) = Q x)
    (hstep : ∀ x, Q x = 0 → ‖T x‖ ≤ r * ‖x‖)
    (x : H) (hx : Q x = 0) (n : ℕ) :
    Q ((T^[n]) x) = 0 ∧ ‖(T^[n]) x‖ ≤ r ^ n * ‖x‖ := by
  induction n with
  | zero =>
    simpa only [iterate_zero_apply, pow_zero, one_mul] using
      And.intro hx (le_rfl : ‖x‖ ≤ ‖x‖)
  | succ n ih =>
    rw [iterate_succ_apply', hcomm, pow_succ']
    exact ⟨ih.1, (hstep _ ih.1).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ih.2 hr)⟩

theorem linear_iterate_fixed (T : H →ₗ[ℝ] H) (y : H) (hy : T y = y) (n : ℕ) :
    (T^[n]) y = y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', ih, hy]

theorem linear_iterate_add (T : H →ₗ[ℝ] H) (x y : H) (n : ℕ) :
    (T^[n]) (x + y) = (T^[n]) x + (T^[n]) y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterate_succ_apply', ih, map_add]

theorem difference_bound (T Q : H →ₗ[ℝ] H) (r : ℝ) (hr : 0 ≤ r)
    (hcomm : ∀ x, Q (T x) = Q x) (hfix : ∀ x, T (Q x) = Q x)
    (hproj : ∀ x, Q (Q x) = Q x)
    (hstep : ∀ x, Q x = 0 → ‖T x‖ ≤ r * ‖x‖)
    (hdiff : ∀ n x, ‖x - (T^[n]) x‖ ≤ ‖x‖)
    (x : H) (j k : ℕ) (hjk : j ≤ k) :
    ‖(T^[j]) x - (T^[k]) x‖ ≤ r ^ j * ‖x - Q x‖ := by
  have he n : (T^[n]) x = (T^[n]) (x - Q x) + Q x := by
    conv_lhs => rw [← sub_add_cancel x (Q x)]
    rw [linear_iterate_add, linear_iterate_fixed T _ (hfix x)]
  have hQ : Q (x - Q x) = 0 := by rw [map_sub, hproj, sub_self]
  rw [he j, he k, add_sub_add_right_eq_sub, ← Nat.sub_add_cancel hjk,
    iterate_add_apply]
  exact (hdiff _ _).trans (iterate_bound T Q r hr hcomm hstep _ hQ j).2

end Papers.LowTotalDegree.BCSHalting.SmoothingPowers
