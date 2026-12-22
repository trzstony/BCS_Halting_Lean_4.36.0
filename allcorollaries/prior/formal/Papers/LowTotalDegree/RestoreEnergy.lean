module

public import Papers.LowTotalDegree.Ambient
import Mathlib.Tactic

/-!
# Energy under square-root restoration

Section 5 of `revised/label-free-final.tex`, "Restoring both marginals".
The estimate includes zero eigenvalues in the ambient space; no commutativity between
the defect and the observables is needed.
-/

@[expose] public section

namespace Papers.LowTotalDegree.Joint

open Matrix Finset Choi

/-- The square-root divided difference is bounded across the gap from zero to `α`, as well
as within the positive part of the spectrum. -/
lemma sqrt_sub_sq_le_div_of_gap {α x y : ℝ} (ha : 0 < α)
    (hx : x = 0 ∨ α ≤ x) (hy : y = 0 ∨ α ≤ y) :
    (√x - √y) ^ 2 ≤ (x - y) ^ 2 / α := by
  rw [le_div_iff₀ ha]
  rcases hx with rfl | hx
  · rcases hy with rfl | hy
    · simp
    · have hy0 : 0 ≤ y := ha.le.trans hy
      simpa only [Real.sqrt_zero, zero_sub, neg_sq, Real.sq_sqrt hy0] using
        (show y * α ≤ y ^ 2 by nlinarith)
  · have hx0 : 0 ≤ x := ha.le.trans hx
    rcases hy with rfl | hy
    · simpa only [Real.sqrt_zero, sub_zero, Real.sq_sqrt hx0] using
        (show x * α ≤ x ^ 2 by nlinarith)
    · have hy0 : 0 ≤ y := ha.le.trans hy
      have hs : α ≤ (√x + √y) ^ 2 := by
        nlinarith [Real.sq_sqrt hx0, Real.sqrt_nonneg x, Real.sqrt_nonneg y,
          mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]
      have hfactor : (√x - √y) * (√x + √y) = x - y := by
        nlinarith [Real.sq_sqrt hx0, Real.sq_sqrt hy0]
      calc
        _ ≤ (√x - √y) ^ 2 * (√x + √y) ^ 2 :=
          mul_le_mul_of_nonneg_left hs (sq_nonneg _)
        _ = (x - y) ^ 2 := by rw [← mul_pow, hfactor]

/-- Hilbert–Schmidt commutator estimate for the square root of a defect with a spectral gap. -/
theorem hs_comm_sqrtM_le_of_gap {d : Type*} [Fintype d] [DecidableEq d]
    {F : Matrix d d ℂ} (hF : F.IsHermitian) {α : ℝ} (ha : 0 < α)
    (hgap : ∀ k : d, Spec.ev hF k = 0 ∨ α ≤ Spec.ev hF k) (B : Matrix d d ℂ) :
    hs (B * Spec.sqrtM hF - Spec.sqrtM hF * B) ≤
      hs (B * F - F * B) / α := by
  unfold Spec.sqrtM
  rw [Spec.hs_comm_fc]
  have he := Spec.hs_comm_fc hF B id
  rw [Spec.fc_id] at he
  rw [he]
  simp only [id_eq, Finset.sum_div]
  refine sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (sqrt_sub_sq_le_div_of_gap ha (hgap j) (hgap k))
    (Complex.normSq_nonneg _)

/-- Ambient list-energy estimate for the single square-root Kraus correction. -/
theorem Setup.energy_sqrtM_le_of_gap {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]
    (S : Setup d ι) {F : Matrix d d ℂ} (hF : F.IsHermitian) {α : ℝ} (ha : 0 < α)
    (hgap : ∀ k : d, Spec.ev hF k = 0 ∨ α ≤ Spec.ev hF k) :
    S.energy (fun _ : Unit => Spec.sqrtM hF) ≤ S.energy (fun _ : Unit => F) / α := by
  unfold Setup.energy lhs
  simp only [Fintype.sum_unique]
  rw [mul_div_assoc, Finset.sum_div]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine sum_le_sum fun i _ => ?_
  rw [mul_div_assoc, div_right_comm _ (Fintype.card d : ℝ) α]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (hs_comm_sqrtM_le_of_gap hF ha hgap (S.B i)) (Nat.cast_nonneg _))
    (S.ν_nonneg i)

end Papers.LowTotalDegree.Joint
