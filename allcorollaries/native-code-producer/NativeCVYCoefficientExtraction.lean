import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic

/-! Coefficient extraction from all finite-field samples, for the
honest polynomial answers in the native CVY verifier. -/
set_option autoImplicit false
set_option maxHeartbeats 260000

namespace HaltingLCS.NativeCVYCoefficientExtraction

open Finset
open scoped BigOperators Polynomial

variable {F : Type*} [Field F] [Fintype F]

/-- A positive power vanishes at zero, so its full field sum is the
multiplicative-group power sum. -/
theorem sum_pow_positive (e : ℕ) (he : 0 < e) :
    (∑ t : F, t ^ e) = if Fintype.card F - 1 ∣ e then -1 else 0 := by
  classical
  let φ : Fˣ ↪ F := ⟨fun x => x, Units.val_injective⟩
  have hφ : univ.map φ = univ \ {(0 : F)} := by
    ext x
    simpa only [mem_map, mem_univ, Function.Embedding.coeFn_mk, true_and, mem_sdiff,
      mem_singleton, φ] using! isUnit_iff_ne_zero
  calc
    (∑ t : F, t ^ e) = ∑ t ∈ univ \ {(0 : F)}, t ^ e := by
      rw [← sum_sdiff ({0} : Finset F).subset_univ, sum_singleton, zero_pow he.ne', add_zero]
    _ = ∑ t : Fˣ, (t ^ e : F) := by simp [φ, ← hφ, univ.sum_map φ]
    _ = _ := FiniteField.sum_pow_units F e

private theorem dvd_shift_iff {m i j : ℕ} (hi : i < m) (hj : j < m) :
    m ∣ m - j + i ↔ i = j := by
  constructor
  · rintro ⟨k,hk⟩
    by_cases hz : k = 0
    · simp only [hz, Nat.mul_zero] at hk
      omega
    by_cases hu : k = 1
    · simp only [hu, Nat.mul_one] at hk
      omega
    have h₂ : 2 ≤ k := by omega
    have hb := Nat.mul_le_mul_left m h₂
    rw [Nat.mul_two, ← hk] at hb
    omega
  · intro hij
    rw [hij]
    have h : m - j + j = m := by omega
    simpa only [h] using (Nat.dvd_refl m)

local notation "Q" => (Fintype.card F - 1)

/-- With degree and coefficient index below `#F-1`, the weighted
evaluation sum isolates the target (with the usual minus sign). -/
theorem extract_coeff (p : F[X]) (j : ℕ) (hj : j < Q) (hp : p.natDegree < Q) :
    (∑ t : F, t ^ (Q-j) * p.eval t) = -p.coeff j := by
  classical
  calc
    (∑ t : F, t ^ (Q-j) * p.eval t) =
        ∑ t : F, ∑ i ∈ range Q, p.coeff i * t ^ (Q-j+i) := by
      apply sum_congr rfl
      intro t _
      rw [Polynomial.eval_eq_sum_range' hp, mul_sum]
      apply sum_congr rfl
      intro i _
      rw [pow_add]
      ac_rfl
    _ = ∑ i ∈ range Q, p.coeff i * (∑ t : F, t ^ (Q-j+i)) := by
      rw [sum_comm]
      simp_rw [mul_sum]
    _ = -p.coeff j := by
      rw [sum_eq_single j]
      · have hpos : 0 < Q-j+j := by omega
        rw [sum_pow_positive _ hpos, ite_eq_left ((dvd_shift_iff hj hj).2 rfl)]
        simp
      · intro i hi hij
        have hi' := mem_range.mp hi
        have hpos : 0 < Q-j+i := by omega
        rw [sum_pow_positive _ hpos, ite_eq_right (fun h => hij ((dvd_shift_iff hi' hj).1 h)),
          mul_zero]
      · intro h
        exact (h (mem_range.mpr hj)).elim

theorem extract_coeff_charTwo [CharP F 2] (p : F[X]) (j : ℕ)
    (hj : j < Q) (hp : p.natDegree < Q) :
    (∑ t : F, t ^ (Q-j) * p.eval t) = p.coeff j := by
  rw [extract_coeff p j hj hp, ← neg_one_mul, CharTwo.neg_one_eq_one, one_mul]

end HaltingLCS.NativeCVYCoefficientExtraction

#print axioms HaltingLCS.NativeCVYCoefficientExtraction.extract_coeff
#print axioms HaltingLCS.NativeCVYCoefficientExtraction.extract_coeff_charTwo
