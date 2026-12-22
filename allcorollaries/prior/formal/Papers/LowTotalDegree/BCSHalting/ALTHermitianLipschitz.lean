module

public import Papers.LowTotalDegree.BCSHalting.ALTHermitianCoarea
public import Papers.LowTotalDegree.BCSHalting.ALTProjectionThreshold
import Mathlib.Tactic

/-! Hilbert--Schmidt spectral functional calculus is Lipschitz with
constant one relative to the Lipschitz bound on the two spectra.
The proof uses both eigenbases and does not assume the matrices commute. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTHermitianLipschitz

open Matrix ALTHermitianCoarea BaseSchmidtMismatch SlofstraSixRows
open ALTProjectionThreshold
open scoped Matrix.Norms.Frobenius

variable {n : Type} [Fintype n] [DecidableEq n]

def spectralMap {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) : Matrix n n ℂ :=
  basis hA.eigenvectorUnitary (weight (f ∘ hA.eigenvalues))

theorem spectralMap_id {A : Matrix n n ℂ} (hA : A.IsHermitian) : spectralMap hA id = A :=
  hA.spectral_theorem.symm

theorem frobenius_sq_entries (M : Matrix n n ℂ) :
    ‖M‖ ^ 2 = ∑ i, ∑ j, Complex.normSq (M i j) := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp only [Real.rpow_two, Complex.sq_norm]
  · positivity

theorem cross_diag_sq (W : Matrix n n ℂ) (lam μ : n → ℝ) :
    ‖weight lam * W - W * weight μ‖ ^ 2 =
      ∑ i, ∑ j, Complex.normSq (W i j) * (lam i - μ j) ^ 2 := by
  rw [frobenius_sq_entries]
  simp only [weight, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (↑(lam i) : ℂ) (W i j), ← mul_sub, ← Complex.ofReal_sub, Complex.normSq_mul,
    Complex.normSq_ofReal, pow_two]

theorem norm_change_two_bases (U V : unitary (Matrix n n ℂ)) (A B : Matrix n n ℂ) :
    ‖basis U A - basis V B‖ =
      ‖A * ((U : Matrix n n ℂ)ᴴ * V) - ((U : Matrix n n ℂ)ᴴ * V) * B‖ := by
  let u : Matrix n n ℂ := U
  let v : Matrix n n ℂ := V
  have hu : uᴴ * u = 1 := Unitary.coe_star_mul_self U
  have hv : vᴴ * v = 1 := Unitary.coe_star_mul_self V
  have he : uᴴ * (basis U A - basis V B) * v =
      A * (uᴴ * v) - (uᴴ * v) * B := by
    change uᴴ * (u * A * uᴴ - v * B * vᴴ) * v = _
    calc
      _ = (uᴴ * u) * A * (uᴴ * v) - (uᴴ * v) * B * (vᴴ * v) := by noncomm_ring
      _ = _ := by rw [hu, hv, Matrix.one_mul, Matrix.mul_one]
  rw [← he]
  change ‖basis U A - basis V B‖ =
    ‖(↑(star U) : Matrix n n ℂ) * (basis U A - basis V B) * (V : Matrix n n ℂ)‖
  rw [frobenius_mul_unitary, frobenius_unitary_mul]

/-- Exact Hilbert--Schmidt Lipschitz bound on genuinely different
Hermitian matrices, using only pairwise comparison of their spectra. -/
theorem spectralMap_lipschitz (A B : Matrix n n ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (f : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ i j, |f (hA.eigenvalues i) - f (hB.eigenvalues j)| ≤
      C * |hA.eigenvalues i - hB.eigenvalues j|) :
    ‖spectralMap hA f - spectralMap hB f‖ ≤ C * ‖A - B‖ := by
  let U := hA.eigenvectorUnitary
  let V := hB.eigenvectorUnitary
  let W : Matrix n n ℂ := (U : Matrix n n ℂ)ᴴ * V
  have he : ‖A - B‖ = ‖weight hA.eigenvalues * W - W * weight hB.eigenvalues‖ := by
    calc
      _ = ‖basis U (weight hA.eigenvalues) - basis V (weight hB.eigenvalues)‖ :=
        congrArg₂ (fun A B : Matrix n n ℂ => ‖A - B‖) hA.spectral_theorem hB.spectral_theorem
      _ = _ := norm_change_two_bases U V _ _
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))]
  unfold spectralMap
  rw [norm_change_two_bases, he, mul_pow, cross_diag_sq, cross_diag_sq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hj := pow_le_pow_left₀ (abs_nonneg _) (h i j) 2
  simp only [mul_pow, sq_abs] at hj
  have hh := mul_le_mul_of_nonneg_left hj (Complex.normSq_nonneg (W i j))
  simpa only [Function.comp_apply, mul_left_comm _ (C ^ 2) _] using hh

end Papers.LowTotalDegree.BCSHalting.ALTHermitianLipschitz
