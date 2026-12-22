import ActualTableBoundary
import Papers.LowTotalDegree.BCSHalting.CornerBasisTransfer
import Papers.LowTotalDegree.BCSHalting.PolarCornerBothSides

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3500
open scoped BigOperators Matrix.Norms.Frobenius ComplexOrder

namespace HaltingLCS.ActualCornerErrors
open Matrix Papers.LowTotalDegree.BCSHalting
open CornerBasisTransfer CornerWordTransport HaltingLCSCornerBoundary PolarCornerBothSides
open SlofstraSixRows (hsDistance frobenius_eq_sqrt_trace)
open BaseRestrictionGap

noncomputable section
variable {n A : Type} [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n ℂ

/-- Fill new coefficient and table labels without changing any already
selected polar factor used for the energy analysis. -/
theorem extend_polars (Q : M) (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) (U : A → U n)
    (old : Set A) (V : old → CornerUnitary Q)
    (hV : ∀ a : old, ‖(U a.val : M) * Q - (V a).val‖ ^ 2 ≤
      ‖(U a.val : M) * Q - Q * (U a.val : M)‖ ^ 2) :
    ∃ P : A → CornerUnitary Q, (∀ a : old, P a.val = V a) ∧
      ∀ a, ‖(U a : M) * Q - (P a).val‖ ^ 2 ≤ ‖(U a : M) * Q - Q * (U a : M)‖ ^ 2 := by
  classical
  choose C hC _ using fun a => exists_both_errors (U a) Q hQ hQQ
  let P (a : A) : CornerUnitary Q := if ha : a ∈ old then V ⟨a,ha⟩ else C a
  refine ⟨P, ?_, ?_⟩
  · intro a
    exact dite_eq_left a.property
  · intro a
    by_cases ha : a ∈ old
    · simp only [P, dite_eq_left ha]
      exact hV ⟨a,ha⟩
    · simp only [P, dite_eq_right ha]
      exact hC a

theorem relative_corner_distance {Q : M} (hQ : Q.IsHermitian) (hQQ : Q * Q = Q)
    (hne : Q ≠ 0) (B : CornerCoordinates Q) (V W : CornerUnitary Q) :
    hsDistance (cornerUnitary B V) (cornerUnitary B W) = ‖V.val - W.val‖ / ‖Q‖ := by
  have h := mass_distance B V W
  have hnorm : ‖Q‖ ^ 2 = Q.trace.re := by
    rw [frobenius_eq_sqrt_trace Q, hQ.eq, hQQ, Real.sq_sqrt]
    have hh := Matrix.posSemidef_conjTranspose_mul_self Q
    rw [hQ.eq,hQQ] at hh
    exact Complex.nonneg_iff.mp hh.trace_nonneg |>.1
  rw [← hnorm] at h
  have hdim : (Fintype.card n : ℝ) ≠ 0 := by
    have hpos : 0 < Fintype.card n := by
      by_contra! h
      have : IsEmpty n := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
      apply hne
      ext a b
      exact isEmptyElim a
    exact_mod_cast hpos.ne'
  have hp : ‖Q‖ ≠ 0 := (norm_pos_iff.mpr hne).ne'
  have hS : hsDistance (cornerUnitary B V) (cornerUnitary B W) ^ 2 =
      (‖V.val - W.val‖ / ‖Q‖) ^ 2 := by
    rw [div_pow]
    have hh : ‖Q‖ ^ 2 * hsDistance (cornerUnitary B V) (cornerUnitary B W) ^ 2 = ‖V.val - W.val‖ ^ 2 := by
      rw [div_mul_eq_mul_div] at h
      exact (div_left_inj₀ hdim).mp h
    exact (eq_div_iff (pow_ne_zero _ hp)).mpr (by simpa only [mul_comm] using hh)
  exact (pow_left_inj₀ (TracialUnitaryQuotient.distance_nonneg _ _)
    (div_nonneg (norm_nonneg _) (norm_nonneg _)) two_ne_zero).mp hS

/-- Common selected polars transport arbitrary pairs of bounded words.
The controlling error is a column error, so shrinking block mass
does not invalidate the conclusion. -/
theorem relative_word_distance {Q : M} (hQ : Q.IsHermitian) (hQQ : Q*Q = Q)
    (hne : Q ≠ 0) (B : CornerCoordinates Q) (F : A → U n) (V : A → CornerUnitary Q)
    (w z : List A) (ε : ℝ)
    (hV : ∀ a, ‖(F a : M) * Q - (V a).val‖ / ‖Q‖ ≤ ε) :
    hsDistance ((w.map (fun a => cornerUnitary B (V a))).prod)
      ((z.map (fun a => cornerUnitary B (V a))).prod) ≤
      atCorner Q (((w.map F).prod : M) - ((z.map F).prod : M)) ‖Q‖ +
        ((w.length + z.length : ℕ) : ℝ) * ε := by
  let X (l : List A) : M := ((l.map F).prod : U n).val * Q
  let Y (l : List A) : CornerUnitary Q := word hQ hQQ V l
  have hsum (l : List A) : ((l.map fun a => ‖(F a : M) * Q - (V a).val‖).sum) / ‖Q‖ ≤
      (l.length : ℝ) * ε := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons, add_div]
      linarith only [hV a, ih]
  have hword (l : List A) : ‖X l - (Y l).val‖ / ‖Q‖ ≤ (l.length : ℝ) * ε :=
    (div_le_div_of_nonneg_right (word_right_error hQ hQQ F V l) (norm_nonneg Q)).trans (hsum l)
  have hmid : atCorner Q (((w.map F).prod : M) - ((z.map F).prod : M)) ‖Q‖ =
      ‖X w - X z‖ / ‖Q‖ := by rw [atCorner, Matrix.sub_mul]
  have htri : ‖(Y w).val - (Y z).val‖ / ‖Q‖ ≤
      ‖X w - (Y w).val‖ / ‖Q‖ + ‖X w - X z‖ / ‖Q‖ + ‖X z - (Y z).val‖ / ‖Q‖ := by
    have he : (Y w).val - (Y z).val = ((Y w).val - X w) + (X w - X z) + (X z - (Y z).val) := by abel
    rw [← add_div, ← add_div, he, norm_sub_rev (X w) (Y w).val]
    exact div_le_div_of_nonneg_right ((norm_add_le _ _).trans
      (add_le_add (norm_add_le _ _) le_rfl)) (norm_nonneg Q)
  rw [← unitary_word B hQ hQQ V w, ← unitary_word B hQ hQQ V z,
    relative_corner_distance hQ hQQ hne, hmid, Nat.cast_add]
  linarith only [htri, hword w, hword z]

end
end HaltingLCS.ActualCornerErrors

#print axioms HaltingLCS.ActualCornerErrors.extend_polars
#print axioms HaltingLCS.ActualCornerErrors.relative_word_distance
