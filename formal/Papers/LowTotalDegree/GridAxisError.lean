module

public import Papers.LowTotalDegree.GridReplacement
import Mathlib.Tactic

/-! Evaluation of the weighted one-point error with the effect M itself,
instead of its square root. In the grid appendix this is Θ_a². -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset RevisedTensor
open scoped ComplexOrder MatrixOrder

variable {N H S Q A : Type*} [Fintype N] [Fintype H] [Fintype S] [Fintype Q] [Fintype A]

/-- Exact averaged one-point error: only the marginal weights and the averaged
compressed effect enter. The matrices for individual questions need not match M. -/
theorem effect_dilation_error_exact [DecidableEq N]
    (r : Q → S → ℝ) (p : Q → ℝ) (hr : ∀ x, ∑ s, r x s = p x)
    (V : S → Matrix H N ℂ) (hV : ∀ s, (V s)ᴴ * V s = 1)
    (E : S → Q → A → Matrix H H ℂ)
    (hE : ∀ s x a, (E s x a).IsHermitian) (hproj : ∀ s x a, E s x a * E s x a = E s x a)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x a, (M x a).IsHermitian)
    (havg : ∀ x a, ∑ s, (r x s : ℂ) • ((V s)ᴴ * E s x a * V s) = (p x : ℂ) • M x a)
    {X : Matrix N N ℂ} (hX : X.IsHermitian) :
    (∑ x, ∑ s, r x s * ∑ a, rectSquare (localDilationError (V s) (E s x a) (M x a) * X)) =
      ((X * X) * (∑ x, (p x : ℂ) • ∑ a, (M x a - M x a * M x a))).trace.re := by
  have hlocal (x : Q) (a : A) :
      (∑ s, r x s * rectSquare (localDilationError (V s) (E s x a) (M x a) * X)) =
        p x * ((X * X) * (M x a - M x a * M x a)).trace.re := by
    simp only [dilation_error_exact _ (hV _) _ (hE _ _ _) (hproj _ _ _) (hM _ _) hX,
      mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h₁ := weighted_sandwich_trace (r x) (fun s => (V s)ᴴ * E s x a * V s) X X
    have h₂ := weighted_sandwich_trace (r x) (fun s => (V s)ᴴ * E s x a * V s) X (M x a * X)
    rw [havg] at h₁ h₂
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h₁ h₂
    simp only [Matrix.mul_assoc] at h₂
    simp_rw [show ∀ s, r x s * (2 * (X * ((V s)ᴴ * E s x a * V s) * M x a * X).trace.re) =
      2 * (r x s * (X * ((V s)ᴴ * E s x a * V s) * M x a * X).trace.re) by
        intro s; ring, ← Finset.mul_sum]
    simp only [Matrix.mul_assoc, ← Finset.sum_mul, hr]
    simp only [Matrix.mul_assoc] at h₁
    rw [h₁, h₂]
    have hcyc (B : Matrix N N ℂ) : (X * (B * X)).trace = ((X * X) * B).trace := by
      rw [← Matrix.mul_assoc X B X, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [show X * (M x a * (M x a * X)) = X * ((M x a * M x a) * X) by
      simp only [Matrix.mul_assoc], hcyc, hcyc]
    simp only [← Matrix.mul_assoc X X, Matrix.trace_sub, Complex.sub_re]
    ring
  simp only [Finset.mul_sum]
  calc
    _ = ∑ x, ∑ a, ∑ s, r x s *
        rectSquare (localDilationError (V s) (E s x a) (M x a) * X) :=
      sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      simp only [hlocal, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
        smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Finset.mul_sum]

/-- The manuscript's `Θ_a² ≤ e` using the nonprojection part of M4. -/
theorem effect_dilation_error_le_defect [DecidableEq N]
    (r : Q → S → ℝ) (p : Q → ℝ)
    (hr : ∀ x, ∑ s, r x s = p x) (hp : ∑ x, p x = 1) (hp₀ : ∀ x, 0 ≤ p x)
    (V : S → Matrix H N ℂ) (hV : ∀ s, (V s)ᴴ * V s = 1)
    (E : S → Q → A → Matrix H H ℂ)
    (hE : ∀ s x a, (E s x a).IsHermitian) (hproj : ∀ s x a, E s x a * E s x a = E s x a)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x a, (M x a).IsHermitian)
    (hc : ∀ x, ∑ a, M x a = 1)
    (havg : ∀ x a, ∑ s, (r x s : ℂ) • ((V s)ᴴ * E s x a * V s) = (p x : ℂ) • M x a)
    {X : Matrix N N ℂ} (hX : X.IsHermitian) :
    (∑ x, ∑ s, r x s * ∑ a, rectSquare (localDilationError (V s) (E s x a) (M x a) * X)) ≤
      blockDefect p M X := by
  rw [effect_dilation_error_exact r p hr V hV E hE hproj M hM havg hX]
  exact block_nonprojective_budget p hp hp₀ M hM hc hX

end Papers.LowTotalDegree.Grid
