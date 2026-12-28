import Mathlib.Tactic

/-! Quantitative transfer of nonnegative row energies through exact
occurrence multiplicities. The compiler supplies its half-marginal lemma. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace HaltingLCS.NativeRevisionOperator
open scoped BigOperators
noncomputable section
variable {X : Type} [Fintype X]
variable (n : X → ℕ) (p e : X → ℝ)
variable (he : ∀ x, 0 ≤ e x)
variable (hMarg : ∀ x, 1 / 2 * p x ≤
  (n x : ℝ) / Fintype.card (Σ x, Fin (n x)))

include he hMarg in
/-- Half the old weighted energy is below the mean of exactly the
copied occurrences. This also permits independently chosen copy errors. -/
theorem weighted_le_copy_mean (f : (Σ x, Fin (n x)) → ℝ)
    (hf : ∀ a, e a.1 ≤ f a) :
    1 / 2 * (∑ r, p r * e r) ≤
      (∑ a, f a) / Fintype.card (Σ x, Fin (n x)) := by
  classical
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset X))
    (fun r _ => mul_le_mul_of_nonneg_right (hMarg r) (he r))
  simp only [mul_assoc, ← Finset.mul_sum] at h
  apply h.trans
  have hEq : (∑ a : (Σ x, Fin (n x)), e a.1) /
        Fintype.card (Σ x, Fin (n x)) =
      ∑ r, (n r : ℝ) /
        Fintype.card (Σ x, Fin (n x)) * e r := by
    rw [Fintype.sum_sigma]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_div]
    apply Finset.sum_congr rfl
    intro r _
    ring
  rw [← hEq]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => hf a) (by positivity)

end
end HaltingLCS.NativeRevisionOperator
#print axioms HaltingLCS.NativeRevisionOperator.weighted_le_copy_mean
