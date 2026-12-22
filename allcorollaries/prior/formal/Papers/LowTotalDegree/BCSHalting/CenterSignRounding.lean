module

public import Papers.LowTotalDegree.BCSHalting.PolarCornerError
import Mathlib.Tactic

/-! Exact finite-matrix sign rounding for the center in §7. A finite
commutative matrix subalgebra is specified here by its orthogonal
projection atoms. The normalized Hilbert--Schmidt bound has factor two
in squared error and works also for zero-mass labels. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.CenterSignRounding

open Matrix Finset SlofstraSixRows PolarCornerError
open scoped BigOperators Matrix.Norms.Frobenius

variable {J n : Type} [Fintype J] [DecidableEq J] [Fintype n] [DecidableEq n]

/-- Finite orthogonal projection atoms including optional zero atoms. -/
structure Atoms (J n : Type) [Fintype J] [DecidableEq J] [Fintype n] [DecidableEq n] where
  p : J → Matrix n n ℂ
  hermitian : ∀ j, (p j).IsHermitian
  mul : ∀ i j, p i * p j = if i = j then p i else 0
  sum : ∑ j, p j = 1

variable (A : Atoms J n)

noncomputable def weight (j : J) : ℝ := (Matrix.trace (A.p j)).re

theorem p_sq (j : J) : A.p j * A.p j = A.p j := by simp [A.mul]

theorem norm_sq_p (j : J) : ‖A.p j‖ ^ 2 = weight A j := by
  rw [norm_sq_gram, (A.hermitian j).eq, p_sq, weight]

theorem weight_nonneg (j : J) : 0 ≤ weight A j := by
  rw [← norm_sq_p]
  positivity

theorem weight_zero_p (j : J) (h : weight A j = 0) : A.p j = 0 := by
  rw [← norm_sq_p, pow_eq_zero_iff (by decide : 2 ≠ 0), norm_eq_zero] at h
  exact h

noncomputable def form (f : J → ℝ) : Matrix n n ℂ :=
  ∑ j, (f j : ℂ) • A.p j

theorem form_one : form A (fun _ => 1) = 1 := by
  simp [form, A.sum]

theorem form_hermitian (f : J → ℝ) : (form A f).IsHermitian := by
  change (form A f)ᴴ = form A f
  simp [form, Matrix.conjTranspose_sum, (A.hermitian _).eq]

theorem form_mul (f g : J → ℝ) :
    form A f * form A g = form A (fun i => f i * g i) := by
  classical
  simp only [form, Matrix.sum_mul, Matrix.mul_sum, smul_mul_assoc, mul_smul_comm,
    smul_smul, A.mul, smul_ite, smul_zero, sum_ite_eq', mem_univ, ite_true, Complex.ofReal_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]

theorem trace_form (f : J → ℝ) :
    (Matrix.trace (form A f)).re = ∑ j, weight A j * f j := by
  simp [form, Matrix.trace_sum, Matrix.trace_smul, Complex.re_sum, weight, mul_comm]

theorem norm_sq_form (f : J → ℝ) :
    ‖form A f‖ ^ 2 = ∑ j, weight A j * f j ^ 2 := by
  rw [norm_sq_gram, (form_hermitian A f).eq, form_mul, trace_form]
  simp only [pow_two]

theorem trace_form_mul (f : J → ℝ) (X : Matrix n n ℂ) :
    (Matrix.trace (form A f * X)).re =
      ∑ j, f j * (Matrix.trace (A.p j * X)).re := by
  simp [form, Matrix.sum_mul, Matrix.trace_sum, Matrix.trace_smul, Complex.re_sum]

/-- Trace-preserving conditional mean coefficient on an atom. -/
noncomputable def coeff (X : Matrix n n ℂ) (j : J) : ℝ :=
  (Matrix.trace (A.p j * (X : Matrix n n ℂ))).re / weight A j

theorem weighted_coeff (X : Matrix n n ℂ) (j : J) :
    weight A j * coeff A X j = (Matrix.trace (A.p j * (X : Matrix n n ℂ))).re := by
  by_cases hj : weight A j = 0
  · simp [hj, weight_zero_p A j hj]
  · rw [coeff, mul_div_cancel₀ _ hj]

theorem abs_coeff_le_one (X : unitary (Matrix n n ℂ)) (j : J) :
    |coeff A X j| ≤ 1 := by
  have htrace : Matrix.trace ((A.p j)ᴴ * ((X : Matrix n n ℂ) * A.p j)) =
      Matrix.trace (A.p j * (X : Matrix n n ℂ)) := by
    rw [(A.hermitian j).eq, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm (A.p j * (X : Matrix n n ℂ)) (A.p j), ← Matrix.mul_assoc, p_sq]
  have hupper : (Matrix.trace (A.p j * (X : Matrix n n ℂ))).re ≤ weight A j := by
    have h := sq_nonneg ‖(X : Matrix n n ℂ) * A.p j - A.p j‖
    rw [square_difference, frobenius_unitary_mul X, norm_sq_p, htrace] at h
    linarith
  have hlower : -weight A j ≤ (Matrix.trace (A.p j * (X : Matrix n n ℂ))).re := by
    have h := sq_nonneg ‖(X : Matrix n n ℂ) * A.p j - (-A.p j)‖
    rw [square_difference, frobenius_unitary_mul X, norm_neg, norm_sq_p,
      Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re, htrace] at h
    linarith
  by_cases hj : weight A j = 0
  · simp [coeff, hj]
  · have hj' := lt_of_le_of_ne (weight_nonneg A j) (Ne.symm hj)
    rw [coeff, abs_div, abs_of_nonneg hj'.le, div_le_iff₀ hj', one_mul]
    exact abs_le.mpr ⟨hlower, hupper⟩

noncomputable def sign (y : ℝ) : ℝ := if 0 ≤ y then 1 else -1

theorem sign_sq (y : ℝ) : sign y ^ 2 = 1 := by
  unfold sign
  split <;> norm_num

theorem sign_mul (y : ℝ) : sign y * y = |y| := by
  by_cases h : 0 ≤ y
  · simp [sign, h, abs_of_nonneg h]
  · simp [sign, h, abs_of_neg (lt_of_not_ge h)]

noncomputable def center (X : Matrix n n ℂ) : Matrix n n ℂ :=
  form A (coeff A X)

noncomputable def rounded (X : Matrix n n ℂ) : Matrix n n ℂ :=
  form A (fun j => sign (coeff A X j))

theorem rounded_square (X : Matrix n n ℂ) : rounded A X * rounded A X = 1 := by
  unfold rounded
  rw [form_mul, ← form_one A]
  congr 1
  funext j
  rw [← pow_two, sign_sq]

theorem rounded_hermitian (X : Matrix n n ℂ) : (rounded A X).IsHermitian :=
  form_hermitian A _

theorem rounded_mem (X : Matrix n n ℂ) : rounded A X ∈ unitary (Matrix n n ℂ) := by
  have hh : star (rounded A X) = rounded A X := rounded_hermitian A X
  exact ⟨by rw [hh, rounded_square], by rw [hh, rounded_square]⟩

/-- The conditional mean residual is trace-orthogonal to every
element of the real center. -/
theorem trace_mean_residual (f : J → ℝ) (X : Matrix n n ℂ) :
    (Matrix.trace (form A f * (X - center A X))).re = 0 := by
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, trace_form_mul, center,
    form_mul, trace_form]
  apply sub_eq_zero.mpr
  apply Finset.sum_congr rfl
  intro j _
  rw [← weighted_coeff A X j]
  ring

/-- The exercised finite-dimensional sign-rounding estimate, before
the common normalization by the state-space dimension. -/
theorem rounded_error (X : unitary (Matrix n n ℂ)) :
    ‖(X : Matrix n n ℂ) - rounded A X‖ ^ 2 ≤
      2 * ‖(X : Matrix n n ℂ) - center A X‖ ^ 2 := by
  have htr := trace_form A (fun _ => 1)
  rw [form_one] at htr
  simp only [mul_one] at htr
  have hn : ‖(X : Matrix n n ℂ)‖ ^ 2 = ∑ j, weight A j := by
    rw [norm_sq_gram]
    change (Matrix.trace (star (X : Matrix n n ℂ) * (X : Matrix n n ℂ))).re = _
    rw [Unitary.coe_star_mul_self X, htr]
  have hbound (j : J) : coeff A X j ^ 2 ≤ |coeff A X j| := by
    have h := mul_le_mul_of_nonneg_left (abs_coeff_le_one A X j) (abs_nonneg (coeff A X j))
    simpa only [← pow_two, sq_abs, mul_one] using h
  have hsum := Finset.sum_le_sum (s := univ) fun j _ =>
    mul_le_mul_of_nonneg_left (hbound j) (weight_nonneg A j)
  rw [square_difference, square_difference, hn]
  simp only [center, rounded, (form_hermitian A _).eq, norm_sq_form, sign_sq,
    mul_one, trace_form_mul, ← weighted_coeff A (X : Matrix n n ℂ)]
  have hleft : (∑ j, sign (coeff A X j) * (weight A j * coeff A X j)) =
      ∑ j, weight A j * |coeff A X j| := by
    apply Finset.sum_congr rfl
    intro j _
    rw [← sign_mul]
    ring
  have hright : (∑ j, coeff A X j * (weight A j * coeff A X j)) =
      ∑ j, weight A j * coeff A X j ^ 2 := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hleft, hright]
  linarith

theorem form_sub (f g : J → ℝ) :
    form A f - form A g = form A (fun j => f j - g j) := by
  simp only [form, Complex.ofReal_sub, sub_smul, sum_sub_distrib]

/-- The conditional mean is the actual trace-orthogonal projection onto
the real center, so it is nearest in Frobenius distance. -/
theorem center_nearest (X : Matrix n n ℂ) (f : J → ℝ) :
    ‖X - center A X‖ ^ 2 ≤ ‖X - form A f‖ ^ 2 := by
  let g j := f j - coeff A X j
  have hg : form A f - center A X = form A g := form_sub A f (coeff A X)
  have hr : X - form A f = (X - center A X) - form A g := by rw [← hg]; abel
  rw [hr, square_difference (X - center A X) (form A g),
    (form_hermitian A g).eq, trace_mean_residual A g X]
  linarith only [sq_nonneg ‖form A g‖]

/-- It suffices to approximate a unitary by any bounded real-center
representative; rounding needs no choice of that representative. -/
theorem rounded_error_le_candidate (X : unitary (Matrix n n ℂ)) (f : J → ℝ) :
    ‖(X : Matrix n n ℂ) - rounded A X‖ ^ 2 ≤
      2 * ‖(X : Matrix n n ℂ) - form A f‖ ^ 2 :=
  (rounded_error A X).trans (mul_le_mul_of_nonneg_left (center_nearest A X f) (by norm_num))

theorem sign_scalar_error (y : ℝ) : (y - sign y) ^ 2 ≤ (y * y - 1) ^ 2 := by
  have he : (y - sign y) ^ 2 = (|y| - 1) ^ 2 := by
    by_cases h : 0 ≤ y
    · rw [sign, ite_eq_left h, abs_of_nonneg h]
    · rw [sign, ite_eq_right h, abs_of_neg (lt_of_not_ge h)]
      ring
  have hl : 1 ≤ (|y| + 1) ^ 2 := by nlinarith [abs_nonneg y, sq_nonneg |y|]
  calc
    (y - sign y) ^ 2 = (|y| - 1) ^ 2 := he
    _ ≤ (|y| - 1) ^ 2 * (|y| + 1) ^ 2 := le_mul_of_one_le_right (sq_nonneg _) hl
    _ = (y * y - 1) ^ 2 := by
      rw [← mul_pow, show (|y| - 1) * (|y| + 1) = |y| ^ 2 - 1 by ring, sq_abs, pow_two]
      ring

/-- An approximate involution already in the real center can itself be
lifted to signs by rounding its coefficients, at no larger squared error
than its involution defect. No boundedness of the coefficients is needed. -/
theorem center_sign_error (f : J → ℝ) :
    ‖form A f - form A (fun j => sign (f j))‖ ^ 2 ≤
      ‖form A f * form A f - 1‖ ^ 2 := by
  rw [form_sub, norm_sq_form, form_mul, ← form_one A, form_sub, norm_sq_form]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (sign_scalar_error (f j))
    (weight_nonneg A j)

/-- The factor-two estimate with squared normalized Hilbert--Schmidt
norm, in the exact form used with a tracial matrix limit. -/
theorem rounded_error_normalized (X : unitary (Matrix n n ℂ)) :
    ‖(X : Matrix n n ℂ) - rounded A X‖ ^ 2 / Fintype.card n ≤
      2 * (‖(X : Matrix n n ℂ) - center A X‖ ^ 2 / Fintype.card n) := by
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (rounded_error A X) (Nat.cast_nonneg _)

end Papers.LowTotalDegree.BCSHalting.CenterSignRounding
