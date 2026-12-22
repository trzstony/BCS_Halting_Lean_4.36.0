import JoinedLaw
import Papers.LowTotalDegree.BCSHalting.HaltingLCSOccurrenceReplacement

set_option autoImplicit false
open scoped BigOperators

/-! Section 4: use only the adjoined labels in the second half of the
mixture, not the full, potentially growing, coefficient list. -/
namespace HaltingLCS.LiteralTests
variable {A : Type} [Fintype A] [DecidableEq A]

def occurrenceMix (c : A → ℚ) (adjoined : Finset A) (a : A) : ℚ :=
  (c a / (∑ b, c b) + if a ∈ adjoined then 1 / (adjoined.card : ℚ) else 0) / 2

omit [DecidableEq A] in
theorem uniformAdjoined_sum [DecidableEq A] (adjoined : Finset A) (h : adjoined.Nonempty) :
    (∑ a : A, (if a ∈ adjoined then 1 / (adjoined.card : ℚ) else 0)) = 1 := by
  rw [← Finset.sum_filter]
  have hfilter : Finset.univ.filter (fun a => a ∈ adjoined) = adjoined := by ext; simp
  rw [hfilter, Finset.sum_const, nsmul_eq_mul, mul_one_div,
    div_self (by exact_mod_cast h.card_ne_zero)]

theorem occurrenceMix_sum (c : A → ℚ) (adjoined : Finset A) (hadj : adjoined.Nonempty)
    (hc : 0 < ∑ a, c a) : ∑ a, occurrenceMix c adjoined a = 1 := by
  unfold occurrenceMix
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_div, div_self hc.ne',
    uniformAdjoined_sum adjoined hadj]
  norm_num

theorem occurrenceMix_nonneg (c : A → ℚ) (adjoined : Finset A)
    (hc : ∀ a, 0 ≤ c a) (a : A) : 0 ≤ occurrenceMix c adjoined a := by
  unfold occurrenceMix
  apply div_nonneg (add_nonneg (div_nonneg (hc a) (Finset.sum_nonneg fun b _ => hc b)) _) (by norm_num)
  split <;> positivity

theorem occurrenceMix_load (c : A → ℚ) (adjoined : Finset A)
    (hc : ∀ a, 0 ≤ c a) (ht : 0 < ∑ a, c a) (L : ℚ)
    (hL : (∑ a, c a) ≤ L) (a : A) : c a ≤ 2 * L * occurrenceMix c adjoined a := by
  have hp : 0 ≤ c a / (∑ b, c b) := div_nonneg (hc a) ht.le
  have hl := mul_le_mul_of_nonneg_left hL hp
  rw [div_mul_cancel₀ _ ht.ne'] at hl
  have hn : 0 ≤ (if a ∈ adjoined then 1 / (adjoined.card : ℚ) else 0) := by
    split <;> positivity
  unfold occurrenceMix
  nlinarith only [hl, mul_nonneg (ht.le.trans hL) hn]

theorem occurrenceMix_adjoined (c : A → ℚ) (adjoined : Finset A)
    (hc : ∀ a, 0 ≤ c a) (a : A) (ha : a ∈ adjoined) :
    1 / (2 * (adjoined.card : ℚ)) ≤ occurrenceMix c adjoined a := by
  rw [occurrenceMix, ite_eq_left ha, mul_comm (2 : ℚ), ← div_div]
  have hn : 0 ≤ c a / (∑ b, c b) := div_nonneg (hc a) (Finset.sum_nonneg fun b _ => hc b)
  linarith only [hn]

theorem occurrenceMix_pos (c : A → ℚ) (adjoined : Finset A)
    (hc : ∀ a, 0 ≤ c a) (ht : 0 < ∑ a, c a)
    (hs : ∀ a, 0 < c a ∨ a ∈ adjoined) (a : A) :
    0 < occurrenceMix c adjoined a := by
  rcases hs a with h | h
  · unfold occurrenceMix
    apply div_pos (add_pos_of_pos_of_nonneg (div_pos h ht) _) (by norm_num)
    split <;> positivity
  · exact (by have := Finset.card_pos.mpr ⟨a, h⟩; positivity : 0 < 1 / (2 * (adjoined.card : ℚ))).trans_le
      (occurrenceMix_adjoined c adjoined hc a h)

end HaltingLCS.LiteralTests

#print axioms HaltingLCS.LiteralTests.occurrenceMix_sum
#print axioms HaltingLCS.LiteralTests.occurrenceMix_load
#print axioms HaltingLCS.LiteralTests.occurrenceMix_adjoined
#print axioms HaltingLCS.LiteralTests.occurrenceMix_pos
