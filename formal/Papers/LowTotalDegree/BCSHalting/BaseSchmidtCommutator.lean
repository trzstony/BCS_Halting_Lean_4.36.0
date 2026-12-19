module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic

/-! The first quantitative estimate in the base-game spectral rounding
argument. A small weighted mismatch of the two local observables controls
Bob's commutator with the Schmidt diagonal. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.BaseSchmidtCommutator

open Matrix Finset
open scoped Matrix.Norms.Frobenius BigOperators

private theorem coordinate_identity (a b : ℝ) (x y : ℂ) :
    Complex.normSq ((a : ℂ) * x - (b : ℂ) * y) +
      Complex.normSq ((b : ℂ) * x - (a : ℂ) * y) =
        (a - b) ^ 2 * (Complex.normSq x + Complex.normSq y) +
          2 * a * b * Complex.normSq (x - y) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  ring

private theorem coordinate_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : ℂ) :
    Complex.normSq (x * (a : ℂ) - (b : ℂ) * x) ≤
      Complex.normSq (x * (a : ℂ) - (b : ℂ) * y) +
        Complex.normSq (x * (b : ℂ) - (a : ℂ) * y) := by
  have hphase : Complex.normSq (x * (a : ℂ) - (b : ℂ) * x) = (a - b) ^ 2 * Complex.normSq x := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero,
      zero_add]
    ring
  rw [mul_comm x (a : ℂ), mul_comm x (b : ℂ), coordinate_identity]
  have hphase' : Complex.normSq ((a : ℂ) * x - (b : ℂ) * x) =
      (a - b) ^ 2 * Complex.normSq x := by simpa only [mul_comm x (a : ℂ)] using hphase
  rw [hphase']
  have h₀ : 0 ≤ (a - b) ^ 2 * Complex.normSq y := mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _)
  have h₁ : 0 ≤ 2 * a * b * Complex.normSq (x - y) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha) hb) (Complex.normSq_nonneg _)
  nlinarith only [h₀, h₁]

variable {n : Type} [Fintype n] [DecidableEq n]

private theorem frobenius_sq_entries (M : Matrix n n ℂ) :
    ‖M‖ ^ 2 = ∑ i, ∑ j, Complex.normSq (M i j) := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp only [Real.rpow_two, Complex.sq_norm]
  · positivity

omit [DecidableEq n] in
private theorem swapped_error (X Y : Matrix n n ℂ) (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (lam : n → ℝ) :
    (∑ i, ∑ j, Complex.normSq (X i j * (lam i : ℂ) - (lam j : ℂ) * Y i j)) =
      ∑ i, ∑ j, Complex.normSq (X i j * (lam j : ℂ) - (lam i : ℂ) * Y i j) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← hX.apply i j, ← hY.apply i j]
  have h : star (X j i * (lam j : ℂ) - (lam i : ℂ) * Y j i) =
      star (X j i) * (lam j : ℂ) - (lam i : ℂ) * star (Y j i) := by
    simp only [Complex.star_def, map_sub, map_mul, Complex.conj_ofReal]
  rw [← h, Complex.star_def, Complex.normSq_conj]

/-- If (D=operatorname{diag}(lambda)) has nonnegative diagonal, then
the Hilbert--Schmidt error in (XD-DY) controls the commutator with (D).
The coefficient is exactly two in squared Frobenius norm. -/
theorem schmidt_commutator_sq_le (X Y : Matrix n n ℂ) (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (lam : n → ℝ) (hlam : ∀ i, 0 ≤ lam i) :
    let D := Matrix.diagonal (fun i => (lam i : ℂ))
    ‖X * D - D * X‖ ^ 2 ≤ 2 * ‖X * D - D * Y‖ ^ 2 := by
  dsimp only
  rw [frobenius_sq_entries, frobenius_sq_entries]
  simp only [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [two_mul]
  nth_rw 2 [← swapped_error X Y hX hY lam]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun j _ => coordinate_le (hlam j) (hlam i) (X i j) (Y i j))

/-- The manuscript's unsquared (sqrt2) bound. -/
theorem schmidt_commutator_le (X Y : Matrix n n ℂ) (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (lam : n → ℝ) (hlam : ∀ i, 0 ≤ lam i) :
    let D := Matrix.diagonal (fun i => (lam i : ℂ))
    ‖X * D - D * X‖ ≤ Real.sqrt 2 * ‖X * D - D * Y‖ := by
  dsimp only
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  exact schmidt_commutator_sq_le X Y hX hY lam hlam

end Papers.LowTotalDegree.BCSHalting.BaseSchmidtCommutator
