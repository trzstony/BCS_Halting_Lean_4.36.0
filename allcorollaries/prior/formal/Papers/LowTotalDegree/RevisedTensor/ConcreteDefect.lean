module

public import Papers.LowTotalDegree.RevisedTensor.HermitianBasis
import Mathlib.Tactic

/-! Linearizing the manuscript's averaged Hilbert--Schmidt defect on covariance matrices. -/

@[expose] public section

namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset
open scoped ComplexOrder MatrixOrder

variable {I N Q A : Type*} [Fintype I] [Fintype N] [Fintype Q] [Fintype A]

/-- A complex bilinear form pairs with an entrywise real covariance. -/
noncomputable def covarianceBilinear (e : I → Matrix N N ℂ)
    (B : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ →ₗ[ℂ] ℂ) :
    Matrix I I ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun P => (∑ i, ∑ j, P i j * B (e i) (e j)).re
      map_add' := fun P Y => by
        simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib, Complex.add_re]
      map_smul' := fun r P => by
        change (∑ i, ∑ j, ((r : ℂ) * P i j) * B (e i) (e j)).re =
          r * (∑ i, ∑ j, P i j * B (e i) (e j)).re
        simp only [mul_assoc, ← Finset.mul_sum, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero] }

omit [Fintype N] in
theorem covarianceBilinear_factor (e : I → Matrix N N ℂ)
    (B : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ →ₗ[ℂ] ℂ)
    (F : Matrix I I ℂ) :
    covarianceBilinear e B (F * Fᵀ) =
      ∑ k, (B (rotateList F e k) (rotateList F e k)).re := by
  change (∑ i, ∑ j, (F * Fᵀ) i j * B (e i) (e j)).re = _
  simp only [← Complex.re_sum, rotateList, map_sum, LinearMap.sum_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul, Finset.mul_sum]
  congr 1
  calc
    _ = ∑ i, ∑ k, ∑ j, (F i k * F j k) * B (e i) (e j) :=
      sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, (F i k * F j k) * B (e i) (e j) := Finset.sum_comm
    _ = _ := by
      refine sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

omit [Fintype N] in
/-- On the square-root columns, evaluating the linearized bilinear form gives
exactly the sum of its diagonal values. -/
theorem covarianceBilinear_columns [DecidableEq I] (e : I → Matrix N N ℂ)
    (B : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ →ₗ[ℂ] ℂ)
    {P : Matrix I I ℂ} (hP : P ∈ realCovariance I) :
    covarianceBilinear e B P =
      ∑ k, (B (covarianceColumn e P k) (covarianceColumn e P k)).re := by
  have h := covarianceBilinear_factor e B (CFC.sqrt P)
  rwa [sqrt_transpose_eq hP.1 (transpose_eq_of_real_hermitian hP.1.isHermitian hP.2),
    CFC.sqrt_mul_sqrt_self P hP.1.nonneg] at h

/-- The complex bilinear polarization of the defect on Hermitian matrices. -/
noncomputable def blockDefectForm (p : Q → ℝ) (M : Q → A → Matrix N N ℂ) :
    Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ
    (fun U V => (U * V).trace - ∑ x, (p x : ℂ) * ∑ a, (U * M x a * V * M x a).trace)
    (fun U V W => by
      simp only [Matrix.add_mul, Matrix.trace_add, Finset.sum_add_distrib, mul_add]
      ring)
    (fun c U V => by
      simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, mul_sub, Finset.mul_sum]
      congr 1
      exact sum_congr rfl fun x _ => sum_congr rfl fun a _ => by ring)
    (fun U V W => by
      simp only [Matrix.add_mul, Matrix.trace_add, Finset.sum_add_distrib, mul_add]
      ring)
    (fun c U V => by
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        mul_sub, Finset.mul_sum]
      congr 1
      exact sum_congr rfl fun x _ => sum_congr rfl fun a _ => by ring)

/-- The manuscript's defect with an explicit finite query law. -/
noncomputable def blockDefect (p : Q → ℝ) (M : Q → A → Matrix N N ℂ)
    (W : Matrix N N ℂ) : ℝ :=
  hsSquare W - ∑ x, p x * ∑ a, (Wᴴ * M x a * W * M x a).trace.re

theorem blockDefectForm_self (p : Q → ℝ) (M : Q → A → Matrix N N ℂ)
    {W : Matrix N N ℂ} (hW : W.IsHermitian) :
    (blockDefectForm p M W W).re = blockDefect p M W := by
  simp only [blockDefectForm, LinearMap.mk₂_apply, blockDefect, hsSquare, hW.eq,
    Complex.sub_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

/-- This is the actual defect used to cut out the manuscript's list domain. -/
noncomputable def blockCovarianceDefect (e : I → Matrix N N ℂ)
    (p : Q → ℝ) (M : Q → A → Matrix N N ℂ) :
    Matrix I I ℂ →L[ℝ] ℝ :=
  covarianceBilinear e (blockDefectForm p M)

theorem blockCovarianceDefect_columns [DecidableEq I] (e : I → Matrix N N ℂ)
    (he : ∀ i, (e i).IsHermitian) (p : Q → ℝ) (M : Q → A → Matrix N N ℂ)
    {P : Matrix I I ℂ} (hP : P ∈ realCovariance I) :
    blockCovarianceDefect e p M P = ∑ i, blockDefect p M (covarianceColumn e P i) := by
  rw [blockCovarianceDefect, covarianceBilinear_columns e _ hP]
  exact sum_congr rfl fun i _ => blockDefectForm_self p M
    (rotateList_hermitian _ (sqrt_is_real hP.1 hP.2) e he i)


omit [Fintype N] in
/-- A pure real-coordinate list has one quadratic contribution. -/
theorem covarianceBilinear_singleton (e : I → Matrix N N ℂ)
    (B : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ →ₗ[ℂ] ℂ) (v : I → ℂ) :
    covarianceBilinear e B (vecMulVec v v) =
      (B (∑ i, v i • e i) (∑ i, v i • e i)).re := by
  change (∑ i, ∑ j, (v i * v j) * B (e i) (e j)).re = _
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

/-- The actual singleton is feasible under the paper's defect budget. -/
theorem blockCovarianceDefect_singleton_feasible (e : I → Matrix N N ℂ)
    (he : ∀ i, (e i).IsHermitian)
    (hexp : ∀ X : Matrix N N ℂ, (∑ a, (X * e a).trace • e a) = X)
    (p : Q → ℝ) (M : Q → A → Matrix N N ℂ) {X : Matrix N N ℂ} (hX : X.IsHermitian)
    (s : ℝ) (hd : blockDefect p M X ≤ s ^ 2) :
    let v : I → ℂ := fun a => (X * e a).trace
    vecMulVec v v ∈ listCovariances e (X * X) (blockCovarianceDefect e p M) s := by
  dsimp only
  obtain ⟨hP, hA⟩ := hermitian_basis_singleton e he hexp hX
  refine ⟨hP, ?_, ?_⟩
  · rw [hA, sub_self]
    exact Matrix.PosSemidef.zero
  · rwa [blockCovarianceDefect, covarianceBilinear_singleton, hexp, blockDefectForm_self p M hX]

omit [Fintype I] [Fintype Q] in
/-- Completeness on both ends preserves the total squared Hilbert--Schmidt weight. -/
theorem block_sqrt_split [DecidableEq N]
    (M K : A → Matrix N N ℂ) (hK : ∀ a, (K a).IsHermitian)
    (hsq : ∀ a, K a * K a = M a) (hM : ∑ a, M a = 1)
    (W : Matrix N N ℂ) :
    (∑ a, ∑ b, hsSquare (K a * W * K b)) = hsSquare W := by
  classical
  have hterm (a b : A) :
      hsSquare (K a * W * K b) = (Wᴴ * M a * W * M b).trace.re := by
    simp only [hsSquare, Matrix.conjTranspose_mul, (hK _).eq]
    rw [show K b * (Wᴴ * K a) * (K a * W * K b) =
          K b * (Wᴴ * ((K a * K a) * W) * K b) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm (K b), Matrix.mul_assoc _ (K b) (K b), hsq, hsq]
    simp only [Matrix.mul_assoc]
  simp only [hterm, ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum]
  congr 2
  calc
    _ = ∑ a, Wᴴ * M a * W := by simp [hM]
    _ = _ := by rw [← Matrix.sum_mul, ← Matrix.mul_sum, hM, mul_one]


omit [Fintype I] in
omit [Fintype A] in
/-- The same-answer component of the ordinary check has squared norm equal to
the trace term in the defect. -/
theorem block_sqrt_diagonal
    (M K : A → Matrix N N ℂ) (hK : ∀ a, (K a).IsHermitian)
    (hsq : ∀ a, K a * K a = M a) (W : Matrix N N ℂ) (a : A) :
    hsSquare (K a * W * K a) = (Wᴴ * M a * W * M a).trace.re := by
  simp only [hsSquare, Matrix.conjTranspose_mul, (hK _).eq]
  rw [show K a * (Wᴴ * K a) * (K a * W * K a) =
        K a * (Wᴴ * ((K a * K a) * W) * K a) by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm (K a), Matrix.mul_assoc _ (K a) (K a), hsq]
  simp only [Matrix.mul_assoc]

/-- Opposite answers contribute exactly the defect, including for non-Hermitian W. -/
theorem blockDefect_off_diagonal [DecidableEq A] [DecidableEq N]
    (p : Q → ℝ) (hp : ∑ x, p x = 1) (M K : Q → A → Matrix N N ℂ)
    (hK : ∀ x a, (K x a).IsHermitian) (hsq : ∀ x a, K x a * K x a = M x a)
    (hM : ∀ x, ∑ a, M x a = 1) (W : Matrix N N ℂ) :
    blockDefect p M W =
      ∑ x, p x * ∑ a, ∑ b ∈ (univ.erase a), hsSquare (K x a * W * K x b) := by
  classical
  have hd (x : Q) :
      (∑ a, ∑ b ∈ (univ.erase a), hsSquare (K x a * W * K x b)) =
        hsSquare W - ∑ a, (Wᴴ * M x a * W * M x a).trace.re := by
    rw [← block_sqrt_split (M x) (K x) (hK x) (hsq x) (hM x) W,
      ← Finset.sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [← block_sqrt_diagonal (M x) (K x) (hK x) (hsq x) W a,
      ← sum_erase_add _ _ (mem_univ a), add_sub_cancel_right]
  simp only [hd, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp, one_mul, blockDefect]


/-- The check removes exactly the defect from the mass of an input matrix. -/
theorem blockDefect_check_mass
    (p : Q → ℝ) (M K : Q → A → Matrix N N ℂ)
    (hK : ∀ x a, (K x a).IsHermitian) (hsq : ∀ x a, K x a * K x a = M x a)
    (W : Matrix N N ℂ) :
    (∑ x, p x * ∑ a, hsSquare (K x a * W * K x a)) =
      hsSquare W - blockDefect p M W := by
  rw [blockDefect, sub_sub_cancel]
  exact sum_congr rfl fun x _ => congrArg (p x * ·)
    (sum_congr rfl fun a _ => block_sqrt_diagonal (M x) (K x) (hK x) (hsq x) W a)

/-- A normalized nonnegative query law gives a nonnegative defect. -/
theorem blockDefect_nonneg [DecidableEq N]
    (p : Q → ℝ) (hp : ∑ x, p x = 1) (hp₀ : ∀ x, 0 ≤ p x)
    (M K : Q → A → Matrix N N ℂ)
    (hK : ∀ x a, (K x a).IsHermitian) (hsq : ∀ x a, K x a * K x a = M x a)
    (hM : ∀ x, ∑ a, M x a = 1) (W : Matrix N N ℂ) :
    0 ≤ blockDefect p M W := by
  classical
  rw [blockDefect_off_diagonal p hp M K hK hsq hM W]
  exact sum_nonneg fun x _ => mul_nonneg (hp₀ x) (sum_nonneg fun a _ =>
    sum_nonneg fun b _ => by
      rw [hsSquare_eq_entry_sum]
      exact sum_nonneg fun _ _ => Complex.normSq_nonneg _)

/-- Without completeness, nonnegative query weights and the square-root
representation still bound the defect above by the input mass. -/
theorem blockDefect_le_mass
    (p : Q → ℝ) (hp₀ : ∀ x, 0 ≤ p x) (M K : Q → A → Matrix N N ℂ)
    (hK : ∀ x a, (K x a).IsHermitian) (hsq : ∀ x a, K x a * K x a = M x a)
    (W : Matrix N N ℂ) :
    blockDefect p M W ≤ hsSquare W := by
  have h : 0 ≤ ∑ x, p x * ∑ a, hsSquare (K x a * W * K x a) :=
    sum_nonneg fun x _ => mul_nonneg (hp₀ x) (sum_nonneg fun a _ => by
      rw [hsSquare_eq_entry_sum]; exact sum_nonneg fun _ _ => Complex.normSq_nonneg _)
  rw [blockDefect_check_mass p M K hK hsq W] at h
  exact sub_nonneg.mp h

end Papers.LowTotalDegree.RevisedTensor
