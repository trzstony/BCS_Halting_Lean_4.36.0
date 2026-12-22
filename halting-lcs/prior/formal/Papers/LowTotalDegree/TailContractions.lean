module

public import Papers.LowTotalDegree.FirstEstimateTail
import Mathlib.Tactic

/-! The tail-loss argument also applies to unsharp binary observables. -/

@[expose] public section

namespace Papers.LowTotalDegree.FirstEstimateTail

open Matrix Finset Real
open scoped MatrixOrder ComplexOrder

private lemma hs_sq_entries {D : ℕ} (Z : Matrix (Fin D) (Fin D) ℂ) :
    ‖Dilation.hs Z‖ ^ 2 = ∑ k, ∑ l, ‖Z k l‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  rfl


private lemma row_norm_sq_le {D : ℕ} {A : Matrix (Fin D) (Fin D) ℂ}
    (hA : (1 - A * Aᴴ).PosSemidef) (k : Fin D) : ∑ l, ‖A k l‖ ^ 2 ≤ 1 := by
  have h := (Complex.nonneg_iff.mp (hA.diag_nonneg (i := k))).1
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
    Complex.sub_re, Complex.re_sum, Complex.one_re, Complex.star_def, Complex.mul_conj',
    ← Complex.ofReal_pow, Complex.ofReal_re] at h
  linarith

/-- The error from replacing the true sign correlation with the weighted tracial correlations
is at most the Hilbert–Schmidt norm of Bob's commutator. -/
theorem tail_correlation_change_contr {D : ℕ} {lam : ℕ → ℝ} (hanti : Antitone lam) (hD : lam D = 0)
    (hnorm : ∑ k : Fin D, lam k = 1) {A B : Matrix (Fin D) (Fin D) ℂ}
    (hA : (1 - A * Aᴴ).PosSemidef) :
    |(A * spectralState lam * B * spectralState lam).trace.re -
      ∑ j, tailWeight lam j * (A * tailProjection j * B * tailProjection j).trace.re| ≤
      ‖Dilation.hs (spectralState lam * B - B * spectralState lam)‖ := by
  have hn (k : Fin D) : 0 ≤ lam k := by
    rw [← hD]
    exact hanti (Nat.le_of_lt k.isLt)
  let a (p : Fin D × Fin D) := √(lam p.1) * ‖A p.1 p.2‖
  let b (p : Fin D × Fin D) := |√(lam p.1) - √(lam p.2)| * ‖B p.2 p.1‖
  have ha : ∑ p, a p ^ 2 ≤ 1 := by
    rw [Fintype.sum_prod_type]
    simp only [a, mul_pow, Real.sq_sqrt (hn _), ← Finset.mul_sum]
    calc
      _ ≤ ∑ k : Fin D, lam k * 1 := sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (row_norm_sq_le hA k) (hn k)
      _ = _ := by simp only [mul_one, hnorm]
  have hb : ∑ p, b p ^ 2 = ‖Dilation.hs (spectralState lam * B - B * spectralState lam)‖ ^ 2 := by
    rw [Fintype.sum_prod_type, hs_sq_entries, Finset.sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    simp only [b, Matrix.sub_apply, spectralState, diagonal_mul, mul_diagonal]
    rw [show (↑√(lam k) : ℂ) * B k l - B k l * ↑√(lam l) =
        ((√(lam k) - √(lam l) : ℝ) : ℂ) * B k l by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm (√(lam l)) (√(lam k))]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt univ a b
  rw [hb, sqrt_sq (norm_nonneg _), Fintype.sum_prod_type] at hcs
  have he := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ha)
    (norm_nonneg (Dilation.hs (spectralState lam * B - B * spectralState lam)))
  rw [sqrt_one, one_mul] at he
  refine le_trans ?_ (hcs.trans he)
  simp only [spectralState, trace_diagonal_pair, weighted_tail_trace hanti hD, ← sum_sub_distrib,
    ← mul_sub]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
  let p := (k, l)
  change |(A p.1 p.2 * B p.2 p.1).re *
    (√(lam p.1) * √(lam p.2) - min (lam p.1) (lam p.2))| ≤ a p * b p
  have hgap := Tensor.sqrt_mul_sub_min_le (hn p.1) (hn p.2)
  rw [Real.sqrt_mul (hn p.1)] at hgap
  calc
    |(A p.1 p.2 * B p.2 p.1).re * (√(lam p.1) * √(lam p.2) - min (lam p.1) (lam p.2))| =
      |(A p.1 p.2 * B p.2 p.1).re| * (√(lam p.1) * √(lam p.2) - min (lam p.1) (lam p.2)) := by
        rw [abs_mul, abs_of_nonneg hgap.1]
    _ ≤ ‖A p.1 p.2 * B p.2 p.1‖ * (√(lam p.1) * |√(lam p.1) - √(lam p.2)|) :=
      mul_le_mul (Complex.abs_re_le_norm _) hgap.2 hgap.1 (norm_nonneg _)
    _ = a p * b p := by rw [norm_mul]; dsimp only [a, b]; ring


/-- The sign displacement is dominated by twice the correlation deficit for contractions. -/
lemma hs_sign_displacement_sq_le {D : ℕ} {X A B : Matrix (Fin D) (Fin D) ℂ}
    (hX : X.IsHermitian) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hA2 : (1 - A * A).PosSemidef) (hB2 : (1 - B * B).PosSemidef) :
    ‖Dilation.hs (A * X - X * B)‖ ^ 2 ≤
      2 * (X * X).trace.re - 2 * (A * X * B * X).trace.re := by
  rw [Dilation.hs_norm_sq]
  simp only [conjTranspose_sub, conjTranspose_mul, hX.eq, hA.eq, hB.eq, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  have hp : (X * X).PosSemidef := by simpa only [hX.eq] using posSemidef_conjTranspose_mul_self X
  have ha := Comparison.re_trace_mul_nonneg hp hA2
  have hb := Comparison.re_trace_mul_nonneg hp hB2
  simp only [Matrix.mul_sub, Matrix.mul_one, trace_sub, Complex.sub_re] at ha hb
  have h1 : (X * A * (A * X)).trace = ((X * X) * (A * A)).trace := by
    rw [show X * A * (A * X) = X * (A * A * X) by simp only [Matrix.mul_assoc],
      trace_mul_cycle' X (A * A) X, ← Matrix.mul_assoc]
  have h2 : (B * X * (X * B)).trace = ((X * X) * (B * B)).trace := by
    rw [show B * X * (X * B) = B * (X * X * B) by simp only [Matrix.mul_assoc],
      trace_mul_comm B]
    simp only [Matrix.mul_assoc]
  have h3 : (X * A * (X * B)).trace = (A * X * B * X).trace := by
    rw [show X * A * (X * B) = X * (A * X * B) by simp only [Matrix.mul_assoc],
      trace_mul_comm X]
  have h4 : (B * X * (A * X)).trace = (A * X * B * X).trace := by
    rw [trace_mul_comm]
    simp only [Matrix.mul_assoc]
  -- Both cross terms and both defects are compared in the same trace convention.
  have ha' : (X * A * (A * X)).trace.re ≤ (X * X).trace.re := by
    rw [h1]; linarith
  have hb' : (B * X * (X * B)).trace.re ≤ (X * X).trace.re := by
    rw [h2]; linarith
  linarith only [ha', hb', congrArg Complex.re h3, congrArg Complex.re h4]

/-- Positivity of the weighted Hilbert–Schmidt pairing bounds Bob's commutator by the sign loss.
This is the binary-observable form of the comparison lemma in Proposition 4.2. -/
theorem sign_commutator_le_contr {D : ℕ} {X A B : Matrix (Fin D) (Fin D) ℂ}
    (hX : X.PosSemidef) (hX1 : (X * X).trace.re = 1) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hA2 : (1 - A * A).PosSemidef) (hB2 : (1 - B * B).PosSemidef) :
    0 ≤ signLoss X A B ∧ ‖Dilation.hs (X * B - B * X)‖ ^ 2 ≤ 8 * signLoss X A B := by
  have hAB := hs_sign_displacement_sq_le hX.isHermitian hA hB hA2 hB2
  have hAA := hs_sign_displacement_sq_le hX.isHermitian hA hA hA2 hA2
  have hBB := hs_sign_displacement_sq_le hX.isHermitian hB hB hB2 hB2
  have hsym : (B * X * A * X).trace = (A * X * B * X).trace := by
    rw [show B * X * A * X = (B * X) * (A * X) by simp only [Matrix.mul_assoc],
      trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hpos : (((A - B) * X * (A - B)) * X).trace.re ≥ 0 := by
    have hD : (A - B)ᴴ = A - B := by rw [conjTranspose_sub, hA.eq, hB.eq]
    exact Comparison.re_trace_mul_nonneg (by
      have h := hX.mul_mul_conjTranspose_same (A - B)
      rwa [hD] at h) hX
  simp only [Matrix.sub_mul, Matrix.mul_sub, trace_sub, Complex.sub_re, hsym] at hpos
  rw [hX1] at hAB hAA hBB
  rw [Dilation.hs_sub, norm_sub_rev, ← Dilation.hs_sub]
  unfold signLoss
  constructor
  · linarith [sq_nonneg ‖Dilation.hs (A * X - X * B)‖]
  · linarith [sq_nonneg ‖Dilation.hs (A * X - X * A)‖]

/-- For each query, the weighted compressed loss is at most the original sign loss plus
the square root of twice that loss. -/
theorem weighted_compressedSignLoss_le_contr {D : ℕ} {lam : ℕ → ℝ}
    (hanti : Antitone lam) (hD : lam D = 0) (hnorm : ∑ k : Fin D, lam k = 1)
    {A B : Matrix (Fin D) (Fin D) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hA2 : (1 - A * A).PosSemidef) (hB2 : (1 - B * B).PosSemidef) :
    ∑ j, tailMass lam j * compressedSignLoss j A B ≤
      signLoss (spectralState lam) A B + √(2 * signLoss (spectralState lam) A B) := by
  have hC := tail_correlation_change_contr hanti hD hnorm (B := B)
    (show (1 - A * Aᴴ).PosSemidef by simpa only [hA.eq] using hA2)
  have hs := sign_commutator_le_contr (spectralState_psd lam)
    ((spectralState_sq_trace hanti hD).trans hnorm) hA hB hA2 hB2
  have hS : ‖Dilation.hs (spectralState lam * B - B * spectralState lam)‖ ≤
      2 * √(2 * signLoss (spectralState lam) A B) := by
    have he : (2 * √(2 * signLoss (spectralState lam) A B)) ^ 2 =
        8 * signLoss (spectralState lam) A B := by
      rw [mul_pow, Real.sq_sqrt (by positivity [hs.1])]; ring
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp
    rw [he]
    exact hs.2
  have hmass : ∑ j : Fin D, tailMass lam j = 1 := (sum_tailMass hD).trans hnorm
  have hrewrite (j : Fin D) :
      tailMass lam j * compressedSignLoss j A B =
        (tailMass lam j -
          tailWeight lam j * (A * tailProjection j * B * tailProjection j).trace.re) / 2 := by
    unfold tailMass compressedSignLoss
    have h : ((j : ℕ) + 1 : ℝ) ≠ 0 := by positivity
    field_simp
  simp only [signLoss] at hS
  simp only [hrewrite, ← sum_div, sum_sub_distrib, hmass, signLoss]
  linarith [le_abs_self ((A * spectralState lam * B * spectralState lam).trace.re -
    ∑ j, tailWeight lam j * (A * tailProjection j * B * tailProjection j).trace.re), hC.trans hS]

/-- Finite-law version of the spectral tail loss bound in Proposition 4.2. Here `δ` is the
symbol-loss parameter, so the mean original sign loss is `δ / 2`. The estimate also applies to
any replacement of Bob's compressed observables that can only improve the mean correlation. -/
theorem mean_tailSignLoss_le_contr {D : ℕ} {ι : Type*} [Fintype ι]
    {lam : ℕ → ℝ} (hanti : Antitone lam) (hD : lam D = 0) (hnorm : ∑ k : Fin D, lam k = 1)
    (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1)
    (A B : ι → Matrix (Fin D) (Fin D) ℂ)
    (hA : ∀ i, (A i).IsHermitian) (hB : ∀ i, (B i).IsHermitian)
    (hA2 : ∀ i, (1 - A i * A i).PosSemidef)
    (hB2 : ∀ i, (1 - B i * B i).PosSemidef)
    {δ : ℝ} (hδ : ∑ i, q i * signLoss (spectralState lam) (A i) (B i) = δ / 2)
    (e : Fin D → ℝ) (he : ∀ j, e j ≤ ∑ i, q i * compressedSignLoss j (A i) (B i)) :
    ∑ j, tailMass lam j * e j ≤ δ / 2 + √δ := by
  let u (i : ι) := signLoss (spectralState lam) (A i) (B i)
  have hu (i : ι) : 0 ≤ u i := (sign_commutator_le_contr (spectralState_psd lam)
    ((spectralState_sq_trace hanti hD).trans hnorm) (hA i) (hB i) (hA2 i) (hB2 i)).1
  have hj : ∑ i, q i * √(2 * u i) ≤ √δ := by
    have hu2 := Real.sum_sqrt_mul_sqrt_le univ (f := q) (g := fun i => q i * (2 * u i)) hq
      (fun i => mul_nonneg (hq i) (by positivity [hu i]))
    have hk : ∑ i, q i * (2 * u i) = δ := by
      calc
        ∑ i, q i * (2 * u i) = ∑ i, 2 * (q i * u i) := sum_congr rfl fun _ _ => by ring
        _ = δ := by rw [← Finset.mul_sum, hδ]; ring
    rw [hq1, hk, sqrt_one, one_mul] at hu2
    refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) hu2
    rw [sqrt_mul (hq i), ← mul_assoc, mul_self_sqrt (hq i)]
  calc
    ∑ j, tailMass lam j * e j ≤ ∑ j, tailMass lam j *
        ∑ i, q i * compressedSignLoss j (A i) (B i) :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (he j) (tailMass_nonneg hanti j)
    _ = ∑ i, q i * ∑ j, tailMass lam j * compressedSignLoss j (A i) (B i) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    _ ≤ ∑ i, q i * (u i + √(2 * u i)) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (weighted_compressedSignLoss_le_contr hanti hD hnorm (hA i) (hB i) (hA2 i) (hB2 i)) (hq i)
    _ ≤ δ / 2 + √δ := by
      simp only [mul_add, sum_add_distrib, show (∑ i, q i * u i) = δ / 2 from hδ]
      linarith

end Papers.LowTotalDegree.FirstEstimateTail
