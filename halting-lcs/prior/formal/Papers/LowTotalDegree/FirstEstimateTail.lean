module

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.LowTotalDegree.Dilation
public import Papers.LowTotalDegree.TensorBookkeeping
import Mathlib.Tactic

/-!
# Spectral tails in the general-state first estimate

The state is written in a Schmidt basis. The finite-rank tail mixture is computed on the
original matrix space; a normalized trace on a tail of rank `j + 1` is represented by the
ambient trace divided by `j + 1`.

This file proves the minimum-eigenvalue formula for the mixture, its Hilbert–Schmidt error
estimate, and the resulting bound on the mean compressed sign loss. It builds the Kraus
instrument, verifies recombination of the tail word POVMs, and derives the general-state
error bound from per-tail tracial word bounds.
-/

@[expose] public section

namespace Papers.LowTotalDegree.FirstEstimateTail

open Matrix Finset Real
open scoped MatrixOrder ComplexOrder

/-- The positive coefficient matrix in a Schmidt basis. -/
noncomputable def spectralState {D : ℕ} (lam : ℕ → ℝ) : Matrix (Fin D) (Fin D) ℂ :=
  diagonal fun k => (√(lam k) : ℂ)

/-- The projection onto coordinates `0, …, j`. -/
def tailProjection {D : ℕ} (j : Fin D) : Matrix (Fin D) (Fin D) ℂ :=
  diagonal fun k => if (k : ℕ) ≤ j then 1 else 0

/-- The difference between two consecutive eigenvalues, using zero for the last successor. -/
noncomputable def tailWeight {D : ℕ} (lam : ℕ → ℝ) (j : Fin D) : ℝ :=
  lam j - lam ((j : ℕ) + 1)

/-- The probability of obtaining a given tail. -/
noncomputable def tailMass {D : ℕ} (lam : ℕ → ℝ) (j : Fin D) : ℝ :=
  ((j : ℕ) + 1 : ℝ) * tailWeight lam j

lemma tailMass_nonneg {D : ℕ} {lam : ℕ → ℝ} (hanti : Antitone lam) (j : Fin D) :
    0 ≤ tailMass lam j := by
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (hanti (Nat.le_succ _)))

lemma sum_tailMass {D : ℕ} {lam : ℕ → ℝ} (hD : lam D = 0) :
    ∑ j : Fin D, tailMass lam j = ∑ k : Fin D, lam k := by
  rw [show (∑ j : Fin D, tailMass lam j) =
      ∑ j ∈ range D, ((j : ℝ) + 1) * (lam j - lam (j + 1)) from
    Fin.sum_univ_eq_sum_range (fun j => ((j : ℝ) + 1) * (lam j - lam (j + 1))) D,
    Fin.sum_univ_eq_sum_range]
  exact Tensor.sum_pi_eq lam hD

lemma spectralState_psd {D : ℕ} (lam : ℕ → ℝ) :
    (spectralState (D := D) lam).PosSemidef :=
  posSemidef_diagonal_iff.mpr fun k => by exact_mod_cast (sqrt_nonneg (lam k))

lemma spectralState_sq_trace {D : ℕ} {lam : ℕ → ℝ} (hanti : Antitone lam) (hD : lam D = 0) :
    ((spectralState (D := D) lam) * spectralState lam).trace.re = ∑ k : Fin D, lam k := by
  have hn (k : Fin D) : 0 ≤ lam k := by
    rw [← hD]
    exact hanti (Nat.le_of_lt k.isLt)
  simp only [spectralState, diagonal_mul_diagonal, trace_diagonal, Complex.re_sum,
    ← Complex.ofReal_mul, Complex.ofReal_re, Real.mul_self_sqrt (hn _)]

/-- Telescoping the layer weights that contribute to the `(k,l)` correlation entry. -/
lemma sum_tail_mask {D : ℕ} {lam : ℕ → ℝ} (hanti : Antitone lam) (hD : lam D = 0)
    (k l : Fin D) :
    ∑ j : Fin D, (if (k : ℕ) ≤ j ∧ (l : ℕ) ≤ j then tailWeight lam j else 0) =
      min (lam k) (lam l) := by
  rw [show (∑ j : Fin D, (if (k : ℕ) ≤ j ∧ (l : ℕ) ≤ j then tailWeight lam j else 0)) =
      ∑ j ∈ range D, (if max (k : ℕ) (l : ℕ) ≤ j then lam j - lam (j + 1) else 0) by
    simpa only [max_le_iff, tailWeight] using
      (Fin.sum_univ_eq_sum_range (fun j => if max (k : ℕ) (l : ℕ) ≤ j then
        lam j - lam (j + 1) else 0) D)]
  have hsub : Ico (max (k : ℕ) (l : ℕ)) D ⊆ range D :=
    fun j hj => mem_range.mpr (mem_Ico.mp hj).2
  rw [← sum_subset hsub (fun j hj hnot => ite_eq_right
    (fun h => hnot (mem_Ico.mpr ⟨h, mem_range.mp hj⟩)))]
  calc
    ∑ j ∈ Ico (max (k : ℕ) (l : ℕ)) D,
        (if max (k : ℕ) (l : ℕ) ≤ j then lam j - lam (j + 1) else 0) =
      ∑ j ∈ Ico (max (k : ℕ) (l : ℕ)) D, (lam j - lam (j + 1)) :=
      sum_congr rfl fun j hj => ite_eq_left (mem_Ico.mp hj).1
    _ = _ := Tensor.sum_tail_w lam hanti hD k.isLt.le l.isLt.le

/-- The trace formula for two copies of a diagonal coefficient matrix. -/
lemma trace_diagonal_pair {D : ℕ} (A B : Matrix (Fin D) (Fin D) ℂ) (d : Fin D → ℝ) :
    (A * diagonal (fun k => (d k : ℂ)) * B * diagonal (fun k => (d k : ℂ))).trace.re =
      ∑ k, ∑ l, (A k l * B l k).re * (d k * d l) := by
  simp only [Matrix.trace, Matrix.diag, mul_diagonal, Complex.re_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_apply]
  simp only [mul_diagonal, Finset.sum_mul, Complex.re_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [show A k l * (d l : ℂ) * B l k * (d k : ℂ) =
    A k l * B l k * ((d k * d l : ℝ) : ℂ) by push_cast; ring]
  simp [Complex.mul_re]

/-- Weighted tail traces act on the `(k,l)` correlation term by `min (λ_k, λ_l)`. -/
theorem weighted_tail_trace {D : ℕ} {lam : ℕ → ℝ} (hanti : Antitone lam) (hD : lam D = 0)
    (A B : Matrix (Fin D) (Fin D) ℂ) :
    ∑ j, tailWeight lam j * (A * tailProjection j * B * tailProjection j).trace.re =
      ∑ k : Fin D, ∑ l : Fin D, (A k l * B l k).re * min (lam k) (lam l) := by
  let d (j k : Fin D) : ℝ := if k ≤ j then 1 else 0
  have hd (j : Fin D) : tailProjection j = diagonal (fun k => (d j k : ℂ)) := by
    unfold tailProjection
    congr 1
    funext k
    change (if k ≤ j then (1 : ℂ) else 0) = (d j k : ℂ)
    by_cases hk : k ≤ j <;> simp [d, hk]
  have he (j k l : Fin D) :
      tailWeight lam j * ((A k l * B l k).re * (d j k * d j l)) =
        (A k l * B l k).re * (if (k : ℕ) ≤ j ∧ (l : ℕ) ≤ j then tailWeight lam j else 0) := by
    change tailWeight lam j * ((A k l * B l k).re * (d j k * d j l)) =
        (A k l * B l k).re * (if k ≤ j ∧ l ≤ j then tailWeight lam j else 0)
    by_cases hk : k ≤ j <;> by_cases hl : l ≤ j <;> simp [d, hk, hl, mul_comm]
  simp only [hd, trace_diagonal_pair, Finset.mul_sum, he]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [← Finset.mul_sum, sum_tail_mask hanti hD]

private lemma hs_sq_entries {D : ℕ} (Z : Matrix (Fin D) (Fin D) ℂ) :
    ‖Dilation.hs Z‖ ^ 2 = ∑ k, ∑ l, ‖Z k l‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  rfl

private lemma row_norm_sq {D : ℕ} {A : Matrix (Fin D) (Fin D) ℂ} (hA : A * Aᴴ = 1)
    (k : Fin D) : ∑ l, ‖A k l‖ ^ 2 = 1 := by
  have h := congrArg (fun M : Matrix (Fin D) (Fin D) ℂ => (M k k).re) hA
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
    Complex.re_sum, Complex.one_re] at h
  simpa only [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re] using h

/-- The error from replacing the true sign correlation with the weighted tracial correlations
is at most the Hilbert–Schmidt norm of Bob's commutator. -/
theorem tail_correlation_change {D : ℕ} {lam : ℕ → ℝ} (hanti : Antitone lam) (hD : lam D = 0)
    (hnorm : ∑ k : Fin D, lam k = 1) {A B : Matrix (Fin D) (Fin D) ℂ} (hA : A * Aᴴ = 1) :
    |(A * spectralState lam * B * spectralState lam).trace.re -
      ∑ j, tailWeight lam j * (A * tailProjection j * B * tailProjection j).trace.re| ≤
      ‖Dilation.hs (spectralState lam * B - B * spectralState lam)‖ := by
  have hn (k : Fin D) : 0 ≤ lam k := by
    rw [← hD]
    exact hanti (Nat.le_of_lt k.isLt)
  let a (p : Fin D × Fin D) := √(lam p.1) * ‖A p.1 p.2‖
  let b (p : Fin D × Fin D) := |√(lam p.1) - √(lam p.2)| * ‖B p.2 p.1‖
  have ha : ∑ p, a p ^ 2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [a, mul_pow, Real.sq_sqrt (hn _), ← Finset.mul_sum, row_norm_sq hA, mul_one, hnorm]
  have hb : ∑ p, b p ^ 2 = ‖Dilation.hs (spectralState lam * B - B * spectralState lam)‖ ^ 2 := by
    rw [Fintype.sum_prod_type, hs_sq_entries, Finset.sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    simp only [b, Matrix.sub_apply, spectralState, diagonal_mul, mul_diagonal]
    rw [show (↑√(lam k) : ℂ) * B k l - B k l * ↑√(lam l) =
        ((√(lam k) - √(lam l) : ℝ) : ℂ) * B k l by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm (√(lam l)) (√(lam k))]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt univ a b
  rw [ha, hb, sqrt_one, one_mul, sqrt_sq (norm_nonneg _), Fintype.sum_prod_type] at hcs
  refine le_trans ?_ hcs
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

/-- The sign disagreement on a normalized coefficient matrix. -/
noncomputable def signLoss {D : ℕ} (X A B : Matrix (Fin D) (Fin D) ℂ) : ℝ :=
  (1 - (A * X * B * X).trace.re) / 2

/-- The conditional sign disagreement after compression, before optimizing Bob's observable. -/
noncomputable def compressedSignLoss {D : ℕ} (j : Fin D)
    (A B : Matrix (Fin D) (Fin D) ℂ) : ℝ :=
  (1 - (A * tailProjection j * B * tailProjection j).trace.re / ((j : ℕ) + 1 : ℝ)) / 2

/-- The Hilbert–Schmidt identity for two projective sign observables. -/
lemma hs_sign_displacement_sq {D : ℕ} {X A B : Matrix (Fin D) (Fin D) ℂ}
    (hX : X.IsHermitian) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hA2 : A * A = 1) (hB2 : B * B = 1) :
    ‖Dilation.hs (A * X - X * B)‖ ^ 2 =
      2 * (X * X).trace.re - 2 * (A * X * B * X).trace.re := by
  rw [Dilation.hs_norm_sq]
  simp only [conjTranspose_sub, conjTranspose_mul, hX.eq, hA.eq, hB.eq, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  have h1 : (X * A * (A * X)).trace = (X * X).trace := by
    rw [show X * A * (A * X) = X * (A * A) * X by simp only [Matrix.mul_assoc], hA2, Matrix.mul_one]
  have h2 : (B * X * (X * B)).trace = (X * X).trace := by
    rw [show B * X * (X * B) = B * (X * X * B) by simp only [Matrix.mul_assoc], trace_mul_comm B,
      Matrix.mul_assoc, hB2, Matrix.mul_one]
  have h3 : (X * A * (X * B)).trace = (A * X * B * X).trace := by
    rw [show X * A * (X * B) = X * (A * X * B) by simp only [Matrix.mul_assoc], trace_mul_comm X]
  have h4 : (B * X * (A * X)).trace = (A * X * B * X).trace := by
    rw [trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [h1, h2, h3, h4]
  ring

/-- Positivity of the weighted Hilbert–Schmidt pairing bounds Bob's commutator by the sign loss.
This is the binary-observable form of the comparison lemma in Proposition 4.2. -/
theorem sign_commutator_le {D : ℕ} {X A B : Matrix (Fin D) (Fin D) ℂ}
    (hX : X.PosSemidef) (hX1 : (X * X).trace.re = 1) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hA2 : A * A = 1) (hB2 : B * B = 1) :
    0 ≤ signLoss X A B ∧ ‖Dilation.hs (X * B - B * X)‖ ^ 2 ≤ 8 * signLoss X A B := by
  have hAB := hs_sign_displacement_sq hX.isHermitian hA hB hA2 hB2
  have hAA := hs_sign_displacement_sq hX.isHermitian hA hA hA2 hA2
  have hBB := hs_sign_displacement_sq hX.isHermitian hB hB hB2 hB2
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
theorem weighted_compressedSignLoss_le {D : ℕ} {lam : ℕ → ℝ}
    (hanti : Antitone lam) (hD : lam D = 0) (hnorm : ∑ k : Fin D, lam k = 1)
    {A B : Matrix (Fin D) (Fin D) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hA2 : A * A = 1) (hB2 : B * B = 1) :
    ∑ j, tailMass lam j * compressedSignLoss j A B ≤
      signLoss (spectralState lam) A B + √(2 * signLoss (spectralState lam) A B) := by
  have hC := tail_correlation_change hanti hD hnorm (B := B) (show A * Aᴴ = 1 by
    rw [hA.eq, hA2])
  have hs := sign_commutator_le (spectralState_psd lam)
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
theorem mean_tailSignLoss_le {D : ℕ} {ι : Type*} [Fintype ι]
    {lam : ℕ → ℝ} (hanti : Antitone lam) (hD : lam D = 0) (hnorm : ∑ k : Fin D, lam k = 1)
    (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1)
    (A B : ι → Matrix (Fin D) (Fin D) ℂ)
    (hA : ∀ i, (A i).IsHermitian) (hB : ∀ i, (B i).IsHermitian)
    (hA2 : ∀ i, A i * A i = 1) (hB2 : ∀ i, B i * B i = 1)
    {δ : ℝ} (hδ : ∑ i, q i * signLoss (spectralState lam) (A i) (B i) = δ / 2)
    (e : Fin D → ℝ) (he : ∀ j, e j ≤ ∑ i, q i * compressedSignLoss j (A i) (B i)) :
    ∑ j, tailMass lam j * e j ≤ δ / 2 + √δ := by
  let u (i : ι) := signLoss (spectralState lam) (A i) (B i)
  have hu (i : ι) : 0 ≤ u i := (sign_commutator_le (spectralState_psd lam)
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
        (weighted_compressedSignLoss_le hanti hD hnorm (hA i) (hB i) (hA2 i) (hB2 i)) (hq i)
    _ ≤ δ / 2 + √δ := by
      simp only [mul_add, sum_add_distrib, show (∑ i, q i * u i) = δ / 2 from hδ]
      linarith

/-- The density matrix is the weighted sum of its nested tail projections. -/
theorem spectralState_sq_decomp {D : ℕ} {lam : ℕ → ℝ} (hanti : Antitone lam) (hD : lam D = 0) :
    spectralState (D := D) lam * spectralState lam =
      ∑ j : Fin D, (tailWeight lam j : ℂ) • tailProjection j := by
  ext k l
  simp only [spectralState, diagonal_mul_diagonal, tailProjection, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  by_cases hkl : k = l
  · subst l
    have hk : 0 ≤ lam k := by
      rw [← hD]
      exact hanti k.isLt.le
    simp only [diagonal_apply_eq, ← Complex.ofReal_mul, Real.mul_self_sqrt hk]
    have he (j : Fin D) :
        (tailWeight lam j : ℂ) * (if (k : ℕ) ≤ j then 1 else 0) =
          ((if (k : ℕ) ≤ j then tailWeight lam j else 0 : ℝ) : ℂ) := by
      split_ifs <;> simp
    have ht := sum_tail_mask hanti hD k k
    simp only [and_self, min_self] at ht
    simp only [he, ← Complex.ofReal_sum, ht]
  · simp [diagonal_apply_ne _ hkl]

/-- Each tail can be sampled on Bob's side by a diagonal Kraus operator. Division on a zero
Schmidt coefficient is interpreted as zero. -/
noncomputable def tailKraus {D : ℕ} (lam : ℕ → ℝ) (j : Fin D) : Matrix (Fin D) (Fin D) ℂ :=
  diagonal fun k => if (k : ℕ) ≤ j then ((√(tailWeight lam j) / √(lam k) : ℝ) : ℂ) else 0

/-- The support projection of a state in its Schmidt basis. -/
noncomputable def stateSupport {D : ℕ} (lam : ℕ → ℝ) : Matrix (Fin D) (Fin D) ℂ := by
  classical
  exact diagonal fun k => if lam k = 0 then 0 else 1

lemma tailKraus_isHermitian {D : ℕ} (lam : ℕ → ℝ) (j : Fin D) :
    (tailKraus lam j).IsHermitian := by
  rw [IsHermitian, tailKraus, diagonal_conjTranspose]
  congr 1
  funext k
  change star (if k ≤ j then ((√(tailWeight lam j) / √(lam k) : ℝ) : ℂ) else 0) =
    if k ≤ j then ((√(tailWeight lam j) / √(lam k) : ℝ) : ℂ) else 0
  by_cases h : k ≤ j <;> simp only [h, ite_true, ite_false, Complex.star_def, Complex.conj_ofReal,
    map_zero]

/-- Applying the Kraus operator produces the (unnormalized) tracial vector on this tail. -/
theorem spectralState_mul_tailKraus {D : ℕ} {lam : ℕ → ℝ} (hanti : Antitone lam)
    (hD : lam D = 0) (j : Fin D) :
    spectralState lam * tailKraus lam j = (√(tailWeight lam j) : ℂ) • tailProjection j := by
  rw [spectralState, tailKraus, tailProjection, diagonal_mul_diagonal, ← diagonal_smul]
  congr 1
  funext k
  by_cases hk : (k : ℕ) ≤ j
  · simp only [hk, ite_true, Pi.smul_apply, smul_eq_mul, mul_one, ← Complex.ofReal_mul]
    congr 1
    have hkn : 0 ≤ lam k := by
      rw [← hD]
      exact hanti k.isLt.le
    rcases hkn.eq_or_lt with hz | hp
    · have hj : lam j = 0 := le_antisymm ((hanti hk).trans hz.ge) (hD ▸ hanti j.isLt.le)
      have hj' : lam ((j : ℕ) + 1) = 0 :=
        le_antisymm ((hanti (Nat.le_succ _)).trans hj.le)
          (hD ▸ hanti (Nat.succ_le_of_lt j.isLt))
      simp [← hz, tailWeight, hj, hj']
    · field_simp [ne_of_gt (sqrt_pos.2 hp)]
  · have hk' : ¬ k ≤ j := hk
    simp [hk']

/-- The tail Kraus squares sum to the support projection, including for singular states. -/
theorem sum_tailKraus_sq {D : ℕ} {lam : ℕ → ℝ} (hanti : Antitone lam) (hD : lam D = 0) :
    ∑ j : Fin D, (tailKraus lam j)ᴴ * tailKraus lam j = stateSupport lam := by
  classical
  have hstar (j : Fin D) : (tailKraus lam j)ᴴ = tailKraus lam j :=
    (tailKraus_isHermitian lam j).eq
  simp only [hstar]
  ext k l
  simp only [tailKraus, diagonal_mul_diagonal, stateSupport, Matrix.sum_apply]
  by_cases hkl : k = l
  · subst l
    simp only [diagonal_apply_eq]
    split_ifs with hk
    · exact sum_eq_zero fun j _ => by split_ifs <;> simp [hk]
    · have hkn : 0 ≤ lam k := by
        rw [← hD]
        exact hanti k.isLt.le
      have hw (j : Fin D) : 0 ≤ tailWeight lam j := sub_nonneg.mpr (hanti (Nat.le_succ _))
      have he (j : Fin D) :
          (if (k : ℕ) ≤ j then ((√(tailWeight lam j) / √(lam k) : ℝ) : ℂ) else 0) *
            (if (k : ℕ) ≤ j then ((√(tailWeight lam j) / √(lam k) : ℝ) : ℂ) else 0) =
            (((if (k : ℕ) ≤ j then tailWeight lam j else 0) / lam k : ℝ) : ℂ) := by
        split_ifs
        · rw [← Complex.ofReal_mul, ← sq, div_pow, Real.sq_sqrt (hw j), Real.sq_sqrt hkn]
        · simp
      simp only [he, ← Complex.ofReal_sum, ← sum_div]
      have ht := sum_tail_mask hanti hD k k
      simp only [and_self, min_self] at ht
      rw [ht, div_self hk, Complex.ofReal_one]
  · simp [diagonal_apply_ne _ hkl]

lemma support_compl_psd {D : ℕ} (lam : ℕ → ℝ) :
    (1 - stateSupport (D := D) lam).PosSemidef := by
  classical
  rw [← diagonal_one, stateSupport, diagonal_sub, posSemidef_diagonal_iff]
  intro k
  split_ifs <;> norm_num

lemma spectralState_mul_support_compl {D : ℕ} (lam : ℕ → ℝ) :
    spectralState (D := D) lam * (1 - stateSupport lam) = 0 := by
  classical
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero, spectralState, stateSupport,
    diagonal_mul_diagonal]
  congr 1
  funext k
  by_cases h : lam k = 0 <;> simp [h]

/-- First use the tail instrument, then its corresponding word POVM; assign the kernel to a
fixed word. Each tail POVM is written on the ambient space, completed arbitrarily off the tail. -/
noncomputable def tailRecombined {D : ℕ} {L : Type*} [DecidableEq L]
    (lam : ℕ → ℝ) (F : Fin D → L → Matrix (Fin D) (Fin D) ℂ) (p₀ p : L) :
    Matrix (Fin D) (Fin D) ℂ :=
  (∑ j, tailKraus lam j * F j p * tailKraus lam j) +
    if p = p₀ then 1 - stateSupport lam else 0

/-- The recombined measurement is complete even when some Schmidt coefficients are zero. -/
theorem tailRecombined_isPOVM {D : ℕ} {L : Type*} [Fintype L] [DecidableEq L]
    {lam : ℕ → ℝ} (hanti : Antitone lam) (hD : lam D = 0)
    {F : Fin D → L → Matrix (Fin D) (Fin D) ℂ} (hF : ∀ j, Comparison.IsPOVM (F j)) (p₀ : L) :
    Comparison.IsPOVM (tailRecombined lam F p₀) := by
  have hstar (j : Fin D) : (tailKraus lam j)ᴴ = tailKraus lam j :=
    (tailKraus_isHermitian lam j).eq
  refine ⟨fun p => ?_, ?_⟩
  · unfold tailRecombined
    refine (posSemidef_sum _ fun j _ => ?_).add ?_
    · simpa only [hstar] using ((hF j).1 p).mul_mul_conjTranspose_same (tailKraus lam j)
    · split_ifs
      · exact support_compl_psd lam
      · exact PosSemidef.zero
  · simp only [tailRecombined, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
    rw [sum_comm]
    have hsum : ∑ j : Fin D, ∑ p, tailKraus lam j * F j p * tailKraus lam j =
        stateSupport lam := by
      rw [← sum_tailKraus_sq hanti hD]
      exact sum_congr rfl fun j _ => by
        rw [← Finset.sum_mul, ← Finset.mul_sum, (hF j).2, Matrix.mul_one, hstar]
    rw [hsum]
    abel

/-- The state-dependent effects of the recombination are exactly the sum of tail effects
sandwiched by the unnormalized tracial states. -/
theorem spectralState_tailRecombined {D : ℕ} {L : Type*} [DecidableEq L]
    {lam : ℕ → ℝ} (hanti : Antitone lam) (hD : lam D = 0)
    (F : Fin D → L → Matrix (Fin D) (Fin D) ℂ) (p₀ p : L) :
    spectralState lam * tailRecombined lam F p₀ p * spectralState lam =
      ∑ j, ((√(tailWeight lam j) : ℂ) • tailProjection j) * F j p *
        ((√(tailWeight lam j) : ℂ) • tailProjection j) := by
  have hker : spectralState (D := D) lam * (if p = p₀ then 1 - stateSupport lam else 0) = 0 := by
    split_ifs
    · exact spectralState_mul_support_compl lam
    · exact Matrix.mul_zero _
  unfold tailRecombined
  rw [Matrix.mul_add, hker, add_zero, Finset.mul_sum, Finset.sum_mul]
  refine sum_congr rfl fun j _ => ?_
  have hcomm : tailKraus lam j * spectralState lam = spectralState lam * tailKraus lam j := by
    simp only [tailKraus, spectralState, diagonal_mul_diagonal]
    congr 1
    funext k
    exact mul_comm _ _
  rw [show spectralState lam * (tailKraus lam j * F j p * tailKraus lam j) * spectralState lam =
      (spectralState lam * tailKraus lam j) * F j p * (tailKraus lam j * spectralState lam) by
    simp only [Matrix.mul_assoc], hcomm, spectralState_mul_tailKraus hanti hD j]

/-- The word loss on a normalized tracial tail, expressed using ambient matrices. -/
noncomputable def tailWordLoss {D : ℕ} {ι S L : Type*} [Fintype ι] [Fintype S] [DecidableEq S]
    [Fintype L] (q : ι → ℝ) (A : ι → S → Matrix (Fin D) (Fin D) ℂ) (ev : ι → L → S)
    (j : Fin D) (F : L → Matrix (Fin D) (Fin D) ℂ) : ℝ :=
  Merge.eV q A ev (tailProjection j) F / ((j : ℕ) + 1 : ℝ)

private lemma dsq_sqrt_smul {D : ℕ} {S : Type*} [Fintype S] {a : ℝ} (ha : 0 ≤ a)
    (X : Matrix (Fin D) (Fin D) ℂ) (M N : S → Matrix (Fin D) (Fin D) ℂ) :
    Comparison.dsq ((√a : ℂ) • X) M N = a * Comparison.dsq X M N := by
  simp only [Comparison.dsq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul,
    smul_eq_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt ha, Complex.re_ofReal_mul,
    Finset.mul_sum, mul_sub]

/-- Exactly the weighted average of normalized tail word losses is realized by the recombined
word POVM on the original state. -/
theorem tailRecombined_wordLoss {D : ℕ} {ι S L : Type*} [Fintype ι] [Fintype S] [DecidableEq S]
    [Fintype L] [DecidableEq L] {lam : ℕ → ℝ} (hanti : Antitone lam) (hD : lam D = 0)
    (q : ι → ℝ) (A : ι → S → Matrix (Fin D) (Fin D) ℂ) (ev : ι → L → S)
    (F : Fin D → L → Matrix (Fin D) (Fin D) ℂ) (hF : ∀ j, Comparison.IsPOVM (F j)) (p₀ : L) :
    Merge.eV q A ev (spectralState lam) (tailRecombined lam F p₀) =
      ∑ j, tailMass lam j * tailWordLoss q A ev j (F j) := by
  let X : Matrix (Fin D) (Fin D) ℂ := spectralState lam
  let G := tailRecombined lam F p₀
  let V (j : Fin D) := (√(tailWeight lam j) : ℂ) • tailProjection j
  have hG : Comparison.IsPOVM G := tailRecombined_isPOVM hanti hD hF p₀
  have hfact (p : L) : X * G p * X = ∑ j, V j * F j p * V j :=
    spectralState_tailRecombined hanti hD F p₀ p
  have h1 : X * X = ∑ p, ∑ j, V j * F j p * V j := by
    calc X * X = X * (∑ p, G p) * X := by rw [hG.2, Matrix.mul_one]
      _ = ∑ p, X * G p * X := by rw [Finset.mul_sum, Finset.sum_mul]
      _ = _ := sum_congr rfl fun p _ => hfact p
  have h2 (i : ι) (a : S) : X * Merge.group ev G i a * X =
      ∑ p ∈ univ.filter (fun p => ev i p = a), ∑ j, V j * F j p * V j := by
    simp only [Merge.group, Finset.mul_sum, Finset.sum_mul, hfact]
  have h3 (i : ι) : Comparison.dsq X (A i) (Merge.group ev G i) =
      ∑ j, Comparison.dsq (V j) (A i) (Merge.group ev (F j) i) := by
    unfold Comparison.dsq
    simp only [Matrix.mul_assoc] at h2 ⊢
    rw [congrArg trace h1]
    simp only [h2]
    simpa only [Comparison.dsq, Matrix.mul_assoc] using
      Merge.ens_error ev V F (fun j => (hF j).2) i (A i)
  have hw (j : Fin D) : 0 ≤ tailWeight lam j := sub_nonneg.mpr (hanti (Nat.le_succ _))
  change Merge.eV q A ev X G = _
  simp only [Merge.eV, h3, V, dsq_sqrt_smul (hw _), Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [tailWordLoss, Merge.eV, tailMass, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  exact sum_congr rfl fun i _ => by
    have hn : ((j : ℕ) + 1 : ℝ) ≠ 0 := by positivity
    field_simp

/-- The general-state estimate follows from the normalized tracial word estimates on the tails.
This combines the matrix-valued recombination with the scalar Jensen calculation. -/
theorem first_estimate_of_tail_word_bounds {D : ℕ} {ι S L : Type*} [Fintype ι] [Fintype S]
    [DecidableEq S] [Fintype L] {lam : ℕ → ℝ}
    (hanti : Antitone lam) (hD : lam D = 0) (hnorm : ∑ k : Fin D, lam k = 1)
    (q : ι → ℝ) (A : ι → S → Matrix (Fin D) (Fin D) ℂ) (ev : ι → L → S)
    (F : Fin D → L → Matrix (Fin D) (Fin D) ℂ) (hF : ∀ j, Comparison.IsPOVM (F j)) (p₀ : L)
    {δ R : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (e : Fin D → ℝ) (he : ∀ j, 0 ≤ e j)
    (hmean : ∑ j, tailMass lam j * e j ≤ δ / 2 + √δ)
    (herr : ∀ j, tailWordLoss q A ev j (F j) ≤ 2 ^ 26 * (1 + R) * e j ^ (1 / 8 : ℝ)) :
    ∃ G : L → Matrix (Fin D) (Fin D) ℂ, Comparison.IsPOVM G ∧
      Merge.eV q A ev (spectralState lam) G ≤ 2 ^ 27 * (1 + R) * δ ^ (1 / 16 : ℝ) := by
  classical
  refine ⟨tailRecombined lam F p₀, tailRecombined_isPOVM hanti hD hF p₀, ?_⟩
  rw [tailRecombined_wordLoss hanti hD q A ev F hF p₀]
  exact Tensor.first_general univ (tailMass lam) e (fun j => tailWordLoss q A ev j (F j))
    hR hδ hδ1 (fun j _ => tailMass_nonneg hanti j) ((sum_tailMass hD).trans hnorm)
    (fun j _ => he j) hmean (fun j _ => herr j)

/-- The ordinary trace of the tail projection is its rank `j + 1`. -/
lemma tailProjection_trace {D : ℕ} (j : Fin D) :
    (tailProjection j).trace.re = ((j : ℕ) + 1 : ℝ) := by
  simp only [tailProjection, trace_diagonal, Complex.re_sum]
  have hr (k : Fin D) :
      (if (k : ℕ) ≤ j then (1 : ℂ) else 0).re = if (k : ℕ) ≤ j then (1 : ℝ) else 0 := by
    split_ifs <;> simp
  rw [sum_congr rfl (fun k _ => hr k),
    Fin.sum_univ_eq_sum_range (fun k => if k ≤ (j : ℕ) then (1 : ℝ) else 0) D, Finset.sum_boole]
  have hfilter : (range D).filter (fun k => k ≤ (j : ℕ)) = range ((j : ℕ) + 1) := by
    ext k
    simp only [mem_filter, mem_range]
    have := j.isLt
    omega
  rw [hfilter, card_range, Nat.cast_add, Nat.cast_one]

/-- The sign of a Hermitian matrix maximizes correlation over all Hermitian contractions.
In particular the sign at a zero eigenvalue can be chosen to be `+1`. -/
theorem exists_trace_maximizing_sign {D : ℕ} {M : Matrix (Fin D) (Fin D) ℂ}
    (hM : M.IsHermitian) :
    ∃ H : Matrix (Fin D) (Fin D) ℂ, H.IsHermitian ∧ H * H = 1 ∧
      ∀ C : Matrix (Fin D) (Fin D) ℂ, (1 - C).PosSemidef → (1 + C).PosSemidef →
        (M * C).trace.re ≤ (M * H).trace.re := by
  let d := hM.eigenvalues
  let U : Matrix (Fin D) (Fin D) ℂ := hM.eigenvectorUnitary
  let s (k : Fin D) : ℝ := if 0 ≤ d k then 1 else -1
  let T : Matrix (Fin D) (Fin D) ℂ := diagonal fun k => (s k : ℂ)
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hT : Tᴴ = T := by
    dsimp only [T]
    rw [diagonal_conjTranspose]
    congr 1
    exact funext fun k => Complex.conj_ofReal (s k)
  have hT2 : T * T = 1 := by
    dsimp only [T]
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext k
    unfold s
    split_ifs <;> norm_num
  refine ⟨U * T * Uᴴ, ?_, ?_, ?_⟩
  · rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hT,
      Matrix.mul_assoc]
  · rw [show (U * T * Uᴴ) * (U * T * Uᴴ) = U * T * (Uᴴ * U) * T * Uᴴ by
      simp only [Matrix.mul_assoc], hU, Matrix.mul_one, Matrix.mul_assoc U T T, hT2,
      Matrix.mul_one, hU']
  · have hMdiag : M = U * diagonal (fun k => (d k : ℂ)) * Uᴴ := by
      have he := hM.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at he
      exact he
    have hc (C : Matrix (Fin D) (Fin D) ℂ) :
        (M * C).trace.re = ∑ k, d k * ((Uᴴ * C * U) k k).re := by
      rw [hMdiag, show U * diagonal (fun k => (d k : ℂ)) * Uᴴ * C =
        U * (diagonal (fun k => (d k : ℂ)) * (Uᴴ * C)) by simp only [Matrix.mul_assoc],
        trace_mul_comm U, Matrix.mul_assoc]
      simp only [Matrix.trace, Matrix.diag, Complex.re_sum, diagonal_mul, Complex.re_ofReal_mul]
    intro C hC₁ hC₂
    have hC₁' : (1 - Uᴴ * C * U).PosSemidef := by
      simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU] using
        hC₁.conjTranspose_mul_mul_same U
    have hC₂' : (1 + Uᴴ * C * U).PosSemidef := by
      simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hU] using
        hC₂.conjTranspose_mul_mul_same U
    have hTU : Uᴴ * (U * T * Uᴴ) * U = T := by
      rw [show Uᴴ * (U * T * Uᴴ) * U = (Uᴴ * U) * T * (Uᴴ * U) by
        simp only [Matrix.mul_assoc], hU, Matrix.one_mul, Matrix.mul_one]
    rw [hc C, hc (U * T * Uᴴ), hTU]
    refine sum_le_sum fun k _ => ?_
    have hlo := (Complex.nonneg_iff.mp (hC₂'.diag_nonneg (i := k))).1
    have hhi := (Complex.nonneg_iff.mp (hC₁'.diag_nonneg (i := k))).1
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Complex.add_re, Complex.one_re] at hlo
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re] at hhi
    simp only [T, diagonal_apply_eq, Complex.ofReal_re]
    by_cases h : 0 ≤ d k
    · simpa only [s, h, ite_true] using
        mul_le_mul_of_nonneg_left (show ((Uᴴ * C * U) k k).re ≤ 1 by linarith) h
    · simpa only [s, h, ite_false] using
        mul_le_mul_of_nonpos_left (show -1 ≤ ((Uᴴ * C * U) k k).re by linarith) (le_of_not_ge h)

/-- A sign chosen from the conditional Alice mean can depend only on the information given by
`key`, not on the full query. The fiber weights do not need to be normalized. Apply this on
each tail, with `key` the pair consisting of the point and the random sign function. -/
theorem exists_conditional_trace_maximizing_sign {D : ℕ} {ι κ : Type*} [Fintype ι]
    [DecidableEq κ] (q : ι → ℝ) (key : ι → κ) (A : ι → Matrix (Fin D) (Fin D) ℂ)
    (hA : ∀ i, (A i).IsHermitian) (C : κ → Matrix (Fin D) (Fin D) ℂ)
    (hC₁ : ∀ k, (1 - C k).PosSemidef) (hC₂ : ∀ k, (1 + C k).PosSemidef) :
    ∃ H : κ → Matrix (Fin D) (Fin D) ℂ,
      (∀ k, (H k).IsHermitian ∧ H k * H k = 1) ∧
      ∀ k, ∑ i ∈ univ.filter (fun i => key i = k), q i * (A i * C k).trace.re ≤
        ∑ i ∈ univ.filter (fun i => key i = k), q i * (A i * H k).trace.re := by
  let M (k : κ) := ∑ i ∈ univ.filter (fun i => key i = k), (q i : ℂ) • A i
  have hM (k : κ) : (M k).IsHermitian := by
    have hAh (i : ι) : (A i)ᴴ = A i := (hA i).eq
    simp only [IsHermitian, M, conjTranspose_sum, conjTranspose_smul, hAh, Complex.star_def,
      Complex.conj_ofReal]
  choose H hH using fun k => exists_trace_maximizing_sign (hM k)
  refine ⟨H, fun k => ⟨(hH k).1, (hH k).2.1⟩, fun k => ?_⟩
  simpa only [M, Finset.sum_mul, Matrix.smul_mul, trace_sum, trace_smul, Complex.re_sum,
    smul_eq_mul, Complex.re_ofReal_mul] using (hH k).2.2 (C k) (hC₁ k) (hC₂ k)

end Papers.LowTotalDegree.FirstEstimateTail
