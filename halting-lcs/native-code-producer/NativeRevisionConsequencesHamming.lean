import Mathlib.Tactic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic

/-! A finite averaging lemma for the revised permutation corollary.
No commutativity or involution hypothesis on the negative assignment enters.
The trace estimates themselves are a separate Fourier-to-projection-game
obligation. -/
set_option autoImplicit false
namespace HaltingLCS.NativeRevisionConsequencesHamming
open scoped BigOperators

/-- Given the two trace bounds and the exact row-wise trace/Hamming
difference identity, the triangle inequality supplies the quantitative
Hamming bound even for arbitrary negative assignments. The weights may
be arbitrary nonnegative normalized real occurrence masses. -/
theorem hamming_of_trace_bounds {I : Type} [Fintype I]
    (w s t fail other : I → ℝ) (eps marker : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)
    (hs : |∑ i, w i * s i| ≤ eps)
    (ht : |∑ i, w i * t i| ≤ eps)
    (he : ∀ i, s i - t i = other i - fail i)
    (htri : ∀ i, marker ≤ fail i + other i) :
    marker / 2 - eps ≤ ∑ i, w i * fail i := by
  have hpt (i : I) : marker - 2 * fail i ≤ s i - t i := by
    rw [he]
    linarith [htri i]
  have hsum : (∑ i, w i * (marker - 2 * fail i)) ≤
      ∑ i, w i * (s i - t i) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpt i) (hw i)
  simp only [mul_sub, Finset.sum_sub_distrib] at hsum
  have hconst : (∑ i, w i * marker) = marker := by
    rw [← Finset.sum_mul, hn, one_mul]
  have htwo : (∑ i, w i * (2 * fail i)) = 2 * (∑ i, w i * fail i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hconst,htwo] at hsum
  linarith [(abs_le.mp hs).2, (abs_le.mp ht).1]

end HaltingLCS.NativeRevisionConsequencesHamming

#print axioms HaltingLCS.NativeRevisionConsequencesHamming.hamming_of_trace_bounds
