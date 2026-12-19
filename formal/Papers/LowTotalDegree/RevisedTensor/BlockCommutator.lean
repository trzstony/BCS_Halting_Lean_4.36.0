module

public import Papers.LowTotalDegree.RevisedTensor.ConcreteDefect
public import Papers.LowTotalDegree.RevisedTensor.RootChange
public import Papers.LowTotalDegree.Comparison
import Mathlib.Tactic

/-! The two trace estimates M4 used in comparing block and point operators. -/

@[expose] public section

namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset
open scoped ComplexOrder MatrixOrder

variable {N Q A : Type*} [Fintype N] [Fintype Q] [Fintype A]

/-- The crossed trace is monotone on the positive cone in both operator slots.
No monotonicity of the square of a matrix is used. -/
theorem cross_trace_mono {X K M : Matrix N N ℂ}
    (hX : X.IsHermitian) (hM : M.PosSemidef) (hK : K.PosSemidef)
    (hD : (K - M).PosSemidef) :
    (X * M * X * M).trace.re ≤ (X * K * X * K).trace.re := by
  have hd₁ : 0 ≤ (X * (K - M) * X * K).trace.re :=
    Comparison.re_trace_mul_nonneg
      (by simpa only [hX.eq] using hD.mul_mul_conjTranspose_same X) hK
  have hd₂ : 0 ≤ (X * M * X * (K - M)).trace.re :=
    Comparison.re_trace_mul_nonneg
      (by simpa only [hX.eq] using hM.mul_mul_conjTranspose_same X) hD
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re] at hd₁ hd₂
  linarith only [hd₁, hd₂]

/-- Exact Hilbert–Schmidt commutator identity, without assumptions on completeness. -/
theorem hermitian_commutator_square {X K : Matrix N N ℂ}
    (hX : X.IsHermitian) (hK : K.IsHermitian) :
    hsSquare (K * X - X * K) =
      2 * ((X * X) * (K * K)).trace.re - 2 * (X * K * X * K).trace.re := by
  have c₁ : ((X * K) * (K * X)).trace = ((X * X) * (K * K)).trace := by
    rw [show X * K * (K * X) = X * (K * K * X) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm X, Matrix.mul_assoc (K * K), Matrix.trace_mul_comm (K * K)]
  have c₂ : ((K * X) * (X * K)).trace = ((X * X) * (K * K)).trace := by
    rw [show K * X * (X * K) = K * (X * X * K) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm K, Matrix.mul_assoc]
  have c₃ : ((K * X) * (K * X)).trace = (X * K * X * K).trace := by
    rw [show K * X * (K * X) = K * (X * K * X) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm K]
  have c₄ : ((X * K) * (X * K)).trace = (X * K * X * K).trace := by
    rw [Matrix.mul_assoc (X * K)]
  simp only [hsSquare, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hX.eq, hK.eq,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, c₁, c₂, c₃, c₄]
  ring

/-- First inequality of M4: the mean square-root commutator cost is at most
twice the manuscript's defect. -/
theorem block_commutator_budget [DecidableEq N]
    (p : Q → ℝ) (hp : ∑ x, p x = 1) (hp₀ : ∀ x, 0 ≤ p x)
    (M K : Q → A → Matrix N N ℂ)
    (hM : ∀ x a, (M x a).PosSemidef) (hK : ∀ x a, (K x a).PosSemidef)
    (horder : ∀ x a, (K x a - M x a).PosSemidef)
    (hsq : ∀ x a, K x a * K x a = M x a) (hcomplete : ∀ x, ∑ a, M x a = 1)
    {X : Matrix N N ℂ} (hX : X.IsHermitian) :
    (∑ x, p x * ∑ a, hsSquare (K x a * X - X * K x a)) ≤ 2 * blockDefect p M X := by
  have hlocal (x : Q) :
      (∑ a, hsSquare (K x a * X - X * K x a)) ≤
        2 * (hsSquare X - ∑ a, (X * M x a * X * M x a).trace.re) := by
    calc
      _ ≤ ∑ a, (2 * ((X * X) * M x a).trace.re -
          2 * (X * M x a * X * M x a).trace.re) := by
        refine sum_le_sum fun a _ => ?_
        rw [hermitian_commutator_square hX (hK x a).isHermitian, hsq]
        linarith only [cross_trace_mono hX (hM x a) (hK x a) (horder x a)]
      _ = _ := by
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Complex.re_sum,
          ← Matrix.trace_sum, hcomplete, mul_one, hsSquare, hX.eq]
        ring
  calc
    _ ≤ ∑ x, p x * (2 * (hsSquare X - ∑ a, (X * M x a * X * M x a).trace.re)) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hlocal x) (hp₀ x)
    _ = _ := by
      simp only [mul_assoc, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp, one_mul,
        blockDefect, hX.eq]
      congr 1
      rw [Finset.mul_sum]
      exact sum_congr rfl fun x _ => by ring

/-- Second inequality of M4: the averaged nonprojection defect is bounded by
the same manuscript defect. -/
theorem block_nonprojective_budget [DecidableEq N]
    (p : Q → ℝ) (hp : ∑ x, p x = 1) (hp₀ : ∀ x, 0 ≤ p x)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x a, (M x a).IsHermitian)
    (hcomplete : ∀ x, ∑ a, M x a = 1)
    {X : Matrix N N ℂ} (hX : X.IsHermitian) :
    ((X * X) * (∑ x, (p x : ℂ) • ∑ a, (M x a - M x a * M x a))).trace.re ≤
      blockDefect p M X := by
  have hlocal (x : Q) :
      (∑ a, ((X * X) * (M x a - M x a * M x a)).trace.re) ≤
        hsSquare X - ∑ a, (X * M x a * X * M x a).trace.re := by
    have hterm (a : A) :
        ((X * X) * (M x a - M x a * M x a)).trace.re ≤
          ((X * X) * M x a).trace.re - (X * M x a * X * M x a).trace.re := by
      have hn := (Complex.nonneg_iff.mp
        (Matrix.posSemidef_conjTranspose_mul_self (M x a * X - X * M x a)).trace_nonneg).1
      change 0 ≤ hsSquare (M x a * X - X * M x a) at hn
      rw [hermitian_commutator_square hX (hM x a)] at hn
      simp only [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
      linarith only [hn]
    refine (sum_le_sum fun a _ => hterm a).trans_eq ?_
    simp only [Finset.sum_sub_distrib, ← Complex.re_sum, ← Matrix.trace_sum,
      ← Matrix.mul_sum, hcomplete, mul_one, hsSquare, hX.eq]
  simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
    smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  refine (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hlocal x) (hp₀ x)).trans_eq ?_
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp, one_mul, blockDefect, hX.eq]


/-- For a positive contraction its positive root dominates the original effect.
The second comparison is a product of commuting positive matrices. -/
theorem sqrt_effect_dominates [DecidableEq N] {M : Matrix N N ℂ}
    (hM : M.PosSemidef) (heff : (1 - M).PosSemidef) :
    (CFC.sqrt M - M).PosSemidef := by
  have hK : (CFC.sqrt M).PosSemidef := (CFC.sqrt_nonneg M).posSemidef
  have hs := CFC.sqrt_mul_sqrt_self M hM.nonneg
  have hcap : (1 - CFC.sqrt M).PosSemidef := by
    refine root_diff_pos hK Matrix.PosSemidef.one ?_
    simpa only [one_mul, hs] using heff
  have hc : Commute (CFC.sqrt M) (1 - CFC.sqrt M) :=
    (Commute.one_right _).sub_right (Commute.refl _)
  have hp := (Commute.mul_nonneg hK.nonneg hcap.nonneg hc).posSemidef
  simpa only [Matrix.mul_sub, mul_one, hs] using hp

/-- First inequality of M4 specialized to the actual square roots of the point POVMs. -/
theorem block_sqrt_commutator_budget [DecidableEq N]
    (p : Q → ℝ) (hp : ∑ x, p x = 1) (hp₀ : ∀ x, 0 ≤ p x)
    (M : Q → A → Matrix N N ℂ)
    (hM : ∀ x a, (M x a).PosSemidef) (hcomplete : ∀ x, ∑ a, M x a = 1)
    {X : Matrix N N ℂ} (hX : X.IsHermitian) :
    (∑ x, p x * ∑ a, hsSquare (CFC.sqrt (M x a) * X - X * CFC.sqrt (M x a))) ≤
      2 * blockDefect p M X := by
  classical
  refine block_commutator_budget p hp hp₀ M (fun x a => CFC.sqrt (M x a)) hM
    (fun x a => (CFC.sqrt_nonneg (M x a)).posSemidef) ?_
    (fun x a => CFC.sqrt_mul_sqrt_self _ (hM x a).nonneg) hcomplete hX
  intro x a
  refine sqrt_effect_dominates (hM x a) ?_
  have h := sum_erase_add univ (M x) (mem_univ a)
  rw [hcomplete] at h
  rw [← h, add_sub_cancel_right]
  exact Matrix.posSemidef_sum _ fun b _ => hM x b


/-- The additional cube comparison used for the dilation-error budget. -/
theorem effect_sqrt_cube_dominates_square [DecidableEq N] {M : Matrix N N ℂ}
    (hM : M.PosSemidef) (heff : (1 - M).PosSemidef) :
    (M * CFC.sqrt M - M * M).PosSemidef := by
  have hs := CFC.sqrt_mul_sqrt_self M hM.nonneg
  have hc : Commute M (CFC.sqrt M) := by
    change M * CFC.sqrt M = CFC.sqrt M * M
    calc
      _ = (CFC.sqrt M * CFC.sqrt M) * CFC.sqrt M := congrArg (· * CFC.sqrt M) hs.symm
      _ = CFC.sqrt M * (CFC.sqrt M * CFC.sqrt M) := Matrix.mul_assoc _ _ _
      _ = _ := congrArg (CFC.sqrt M * ·) hs
  have hp := (Commute.mul_nonneg hM.nonneg (sqrt_effect_dominates hM heff).nonneg
    (hc.sub_right (Commute.refl _))).posSemidef
  simpa only [Matrix.mul_sub] using hp

end Papers.LowTotalDegree.RevisedTensor
