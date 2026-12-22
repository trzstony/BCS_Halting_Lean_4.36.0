module

public import Papers.LowTotalDegree.RevisedTensor.BlockCommutator
import Mathlib.Tactic

/-! Rectangular one-point replacement in the common block dilation for M3. -/

@[expose] public section

namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset
open scoped ComplexOrder MatrixOrder

variable {N H A : Type*} [Fintype N] [Fintype H] [Fintype A]

/-- Rectangular Hilbert--Schmidt squared norm, with unnormalized trace. -/
noncomputable def rectSquare (W : Matrix H N ℂ) : ℝ := (Wᴴ * W).trace.re

/-- The one-point error on the original space before multiplying by its state root. -/
noncomputable def localDilationError
    (V : Matrix H N ℂ) (E : Matrix H H ℂ) (K : Matrix N N ℂ) :
    Matrix H N ℂ := E * V - V * K

/-- The pair of cross terms in the one-point error expansion have equal real trace. -/
theorem dilation_cross_terms (X A K : Matrix N N ℂ)
    (hX : X.IsHermitian) (hA : A.IsHermitian) (hK : K.IsHermitian) :
    (X * A * K * X).trace.re = (X * K * A * X).trace.re := by
  have h := congrArg Complex.re (Matrix.trace_conjTranspose (X * A * K * X))
  simpa only [Complex.star_def, Complex.conj_re, Matrix.conjTranspose_mul, hX.eq, hA.eq, hK.eq,
    Matrix.mul_assoc] using h.symm

/-- The exact local error identity before averaging the compressed projection. -/
theorem dilation_error_exact [DecidableEq N]
    (V : Matrix H N ℂ) (hV : Vᴴ * V = 1)
    (E : Matrix H H ℂ) (hE : E.IsHermitian) (hproj : E * E = E)
    {K X : Matrix N N ℂ} (hK : K.IsHermitian) (hX : X.IsHermitian) :
    rectSquare (localDilationError V E K * X) =
      (X * (Vᴴ * E * V) * X).trace.re + (X * (K * K) * X).trace.re -
        2 * (X * (Vᴴ * E * V) * K * X).trace.re := by
  have hA : (Vᴴ * E * V).IsHermitian := by
    change (Vᴴ * E * V)ᴴ = Vᴴ * E * V
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hE.eq,
      Matrix.mul_assoc]
  have hEE : (X * (Vᴴ * E) * (E * V * X)).trace =
      (X * (Vᴴ * E * V) * X).trace := by
    have h : X * (Vᴴ * E) * (E * V * X) = X * (Vᴴ * ((E * E) * V) * X) := by
      simp only [Matrix.mul_assoc]
    rw [h, hproj]
    simp only [Matrix.mul_assoc]
  have hKK : (X * (K * Vᴴ) * (V * K * X)).trace = (X * (K * K) * X).trace := by
    have h : X * (K * Vᴴ) * (V * K * X) = X * (K * ((Vᴴ * V) * K) * X) := by
      simp only [Matrix.mul_assoc]
    rw [h, hV, one_mul]
    simp only [Matrix.mul_assoc]
  have hEK : X * (Vᴴ * E) * (V * K * X) = X * (Vᴴ * E * V) * K * X := by
    simp only [Matrix.mul_assoc]
  have hKE : X * (K * Vᴴ) * (E * V * X) = X * K * (Vᴴ * E * V) * X := by
    simp only [Matrix.mul_assoc]
  simp only [rectSquare, localDilationError, Matrix.sub_mul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul, hX.eq, hK.eq, hE.eq, Matrix.mul_sub, Matrix.trace_sub,
    Complex.sub_re, hEE, hKK, hEK, hKE, ← dilation_cross_terms X _ K hX hA hK]
  ring

omit [Fintype N] in
/-- Matrix-valued squared triangle bound, in a form that can be summed before
taking any vector state. -/
theorem adjoint_sub_mul_le (L R : Matrix H N ℂ) :
    (2 • (Lᴴ * L + Rᴴ * R) - (L - R)ᴴ * (L - R)).PosSemidef := by
  have h : 2 • (Lᴴ * L + Rᴴ * R) - (L - R)ᴴ * (L - R) =
      (L + R)ᴴ * (L + R) := by
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.add_mul,
      Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, two_nsmul]
    abel
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- The sum of unrestricted one-point error effects is at most four times identity. -/
theorem dilation_error_uniform [DecidableEq N] [DecidableEq H]
    (V : Matrix H N ℂ) (hV : Vᴴ * V = 1)
    (E : A → Matrix H H ℂ) (K : A → Matrix N N ℂ)
    (hE : ∀ a, (E a).IsHermitian) (hproj : ∀ a, E a * E a = E a)
    (hsE : ∑ a, E a = 1)
    (hK : ∀ a, (K a).IsHermitian) (hsK : ∑ a, K a * K a = 1) :
    (4 • (1 : Matrix N N ℂ) -
      ∑ a, (localDilationError V (E a) (K a))ᴴ *
        localDilationError V (E a) (K a)).PosSemidef := by
  have hL (a : A) : (E a * V)ᴴ * (E a * V) = Vᴴ * E a * V := by
    rw [Matrix.conjTranspose_mul, (hE a).eq,
      show Vᴴ * E a * (E a * V) = Vᴴ * (E a * E a) * V by simp only [Matrix.mul_assoc],
      hproj]
  have hR (a : A) : (V * K a)ᴴ * (V * K a) = K a * K a := by
    rw [Matrix.conjTranspose_mul, (hK a).eq,
      show K a * Vᴴ * (V * K a) = K a * ((Vᴴ * V) * K a) by simp only [Matrix.mul_assoc],
      hV, one_mul]
  have h := Matrix.posSemidef_sum (R := ℂ) univ fun a _ =>
    adjoint_sub_mul_le (E a * V) (V * K a)
  simp only [hL, hR, Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_add_distrib,
    ← Matrix.sum_mul, ← Matrix.mul_sum, hsE, hsK] at h
  rw [Matrix.mul_one, hV] at h
  change (2 • ((1 : Matrix N N ℂ) + 1) -
    ∑ a, (localDilationError V (E a) (K a))ᴴ *
      localDilationError V (E a) (K a)).PosSemidef at h
  rw [← two_nsmul, smul_smul] at h
  norm_num at h ⊢
  exact h


omit [Fintype H] [Fintype A] in
theorem weighted_sandwich_trace {S : Type*} [Fintype S]
    (r : S → ℝ) (B : S → Matrix N N ℂ) (L R : Matrix N N ℂ) :
    (∑ s, r s * (L * B s * R).trace.re) =
      (L * (∑ s, (r s : ℂ) • B s) * R).trace.re := by
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- The exact averaged dilation cost for the coupling's one-point marginal.
The projection need not compress to the same operator for every individual block. -/
theorem dilation_error_averaged [DecidableEq N] {S Q : Type*} [Fintype S] [Fintype Q]
    (r : Q → S → ℝ) (p : Q → ℝ) (hr : ∀ x, ∑ s, r x s = p x) (hp : ∑ x, p x = 1)
    (V : S → Matrix H N ℂ) (hV : ∀ s, (V s)ᴴ * V s = 1)
    (E : S → Q → A → Matrix H H ℂ)
    (hE : ∀ s x a, (E s x a).IsHermitian) (hproj : ∀ s x a, E s x a * E s x a = E s x a)
    (M K : Q → A → Matrix N N ℂ) (hK : ∀ x a, (K x a).IsHermitian)
    (hsq : ∀ x a, K x a * K x a = M x a) (hM : ∀ x, ∑ a, M x a = 1)
    (havg : ∀ x a, ∑ s, (r x s : ℂ) • ((V s)ᴴ * E s x a * V s) = (p x : ℂ) • M x a)
    {X : Matrix N N ℂ} (hX : X.IsHermitian) :
    (∑ x, ∑ s, r x s * ∑ a, rectSquare (localDilationError (V s) (E s x a) (K x a) * X)) =
      2 * hsSquare X - 2 * ∑ x, p x * ∑ a, ((X * X) * M x a * K x a).trace.re := by
  have hlocal (x : Q) (a : A) :
      (∑ s, r x s * rectSquare (localDilationError (V s) (E s x a) (K x a) * X)) =
        2 * (p x * (X * M x a * X).trace.re) -
          2 * (p x * ((X * X) * M x a * K x a).trace.re) := by
    simp only [dilation_error_exact _ (hV _) _ (hE _ _ _) (hproj _ _ _) (hK _ _) hX,
      hsq, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h₁ := weighted_sandwich_trace (r x) (fun s => (V s)ᴴ * E s x a * V s) X X
    have h₂ := weighted_sandwich_trace (r x) (fun s => (V s)ᴴ * E s x a * V s) X (K x a * X)
    rw [havg] at h₁ h₂
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h₁ h₂
    rw [← Finset.sum_mul, hr, h₁]
    have hcyc (B : Matrix N N ℂ) : (X * B * (K x a * X)).trace =
        ((X * X) * B * K x a).trace := by
      rw [show X * B * (K x a * X) = (X * B * K x a) * X by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm _ X]
      simp only [Matrix.mul_assoc]
    have h₃ : (∑ s, r x s * (2 * (X * ((V s)ᴴ * E s x a * V s) * K x a * X).trace.re)) =
        2 * (p x * ((X * X) * M x a * K x a).trace.re) := by
      calc
        _ = 2 * ∑ s, r x s * (X * ((V s)ᴴ * E s x a * V s) * (K x a * X)).trace.re := by
          rw [Finset.mul_sum]
          refine sum_congr rfl fun s _ => ?_
          rw [Matrix.mul_assoc (X * ((V s)ᴴ * E s x a * V s))]
          ring
        _ = _ := by rw [h₂, hcyc]
    rw [h₃]
    ring
  have hm (x : Q) : (∑ a, (X * M x a * X).trace.re) = hsSquare X := by
    simp only [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul,
      ← Matrix.mul_sum, hM, mul_one, hsSquare, hX.eq]
  calc
    _ = ∑ x, ∑ a, ∑ s, r x s *
        rectSquare (localDilationError (V s) (E s x a) (K x a) * X) := by
      refine sum_congr rfl fun x _ => ?_
      simp only [Finset.mul_sum]
      exact Finset.sum_comm
    _ = _ := by
      simp only [hlocal, Finset.sum_sub_distrib, ← Finset.mul_sum, hm,
        ← Finset.sum_mul, hp, one_mul]


omit [Fintype H] in
/-- Comparison which turns the exact averaged dilation cost into the M4 budget. -/
theorem dilation_cube_budget [DecidableEq N] {Q : Type*} [Fintype Q]
    (p : Q → ℝ) (hp : ∑ x, p x = 1) (hp₀ : ∀ x, 0 ≤ p x)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x a, (M x a).PosSemidef)
    (hc : ∀ x, ∑ a, M x a = 1)
    {X : Matrix N N ℂ} (hX : X.IsHermitian) :
    hsSquare X - (∑ x, p x * ∑ a, ((X * X) * M x a * CFC.sqrt (M x a)).trace.re) ≤
      blockDefect p M X := by
  classical
  have hXX : (X * X).PosSemidef := by
    simpa only [hX.eq] using Matrix.posSemidef_conjTranspose_mul_self X
  have hcap (x : Q) (a : A) : (1 - M x a).PosSemidef := by
    have ht := sum_erase_add univ (M x) (mem_univ a)
    rw [hc] at ht
    rw [← ht, add_sub_cancel_right]
    exact Matrix.posSemidef_sum _ fun b _ => hM x b
  have hterm (x : Q) (a : A) :
      ((X * X) * (M x a * M x a)).trace.re ≤
        ((X * X) * M x a * CFC.sqrt (M x a)).trace.re := by
    have h := Comparison.re_trace_mul_nonneg hXX
      (effect_sqrt_cube_dominates_square (hM x a) (hcap x a))
    simpa only [Matrix.mul_sub, Matrix.mul_assoc, Matrix.trace_sub, Complex.sub_re,
      sub_nonneg] using h
  have hm (x : Q) : (∑ a, ((X * X) * M x a).trace.re) = hsSquare X := by
    simp only [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, hc, mul_one, hsSquare, hX.eq]
  have he : ((X * X) * (∑ x, (p x : ℂ) • ∑ a, (M x a - M x a * M x a))).trace.re =
      hsSquare X - (∑ x, p x * ∑ a, ((X * X) * (M x a * M x a)).trace.re) := by
    simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
      smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Matrix.trace_sub, Complex.sub_re,
      Finset.sum_sub_distrib, hm, mul_sub, ← Finset.sum_mul, hp, one_mul]
  have hb := block_nonprojective_budget p hp hp₀ M (fun x a => (hM x a).isHermitian) hc hX
  rw [he] at hb
  exact (sub_le_sub_left (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun a _ => hterm x a) (hp₀ x)) _).trans hb


/-- The averaged squared one-point replacement cost is at most twice the defect. -/
theorem dilation_error_budget [DecidableEq N] {S Q : Type*} [Fintype S] [Fintype Q]
    (r : Q → S → ℝ) (p : Q → ℝ)
    (hr : ∀ x, ∑ s, r x s = p x) (hp : ∑ x, p x = 1) (hp₀ : ∀ x, 0 ≤ p x)
    (V : S → Matrix H N ℂ) (hV : ∀ s, (V s)ᴴ * V s = 1)
    (E : S → Q → A → Matrix H H ℂ)
    (hE : ∀ s x a, (E s x a).IsHermitian) (hproj : ∀ s x a, E s x a * E s x a = E s x a)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x a, (M x a).PosSemidef)
    (hc : ∀ x, ∑ a, M x a = 1)
    (havg : ∀ x a, ∑ s, (r x s : ℂ) • ((V s)ᴴ * E s x a * V s) = (p x : ℂ) • M x a)
    {X : Matrix N N ℂ} (hX : X.IsHermitian) :
    (∑ x, ∑ s, r x s * ∑ a,
      rectSquare (localDilationError (V s) (E s x a) (CFC.sqrt (M x a)) * X)) ≤
      2 * blockDefect p M X := by
  rw [dilation_error_averaged r p hr hp V hV E hE hproj M (fun x a => CFC.sqrt (M x a))
    (fun x a => (CFC.sqrt_nonneg (M x a)).posSemidef.isHermitian)
    (fun x a => CFC.sqrt_mul_sqrt_self _ (hM x a).nonneg) hc havg hX]
  linarith only [dilation_cube_budget p hp hp₀ M hM hc hX]

end Papers.LowTotalDegree.RevisedTensor
