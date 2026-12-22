module

public import Papers.LowTotalDegree.BCSHalting.CVYFullExpanderPoincare
public import Papers.LowTotalDegree.BCSHalting.PolarCornerError
import Mathlib.Tactic

/-! Apply the pinned expander to all real and imaginary matrix entries at
once, with the actual Frobenius variance and trace Dirichlet form. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYFullMatrixPoincare

open Matrix Finset Cslib CVYFullExpanderPoincare PolarCornerError
open scoped BigOperators Matrix.Norms.Frobenius

variable {n I K : Type} [Fintype n] [DecidableEq n] [Fintype I] [Nonempty I]
variable [Fintype K] [Nonempty K]
local notation "M" => Matrix n n ℂ

def mean (X : I → M) : M :=
  Matrix.of fun a b => ⟨𝔼 i, (X i a b).re, 𝔼 i, (X i a b).im⟩

def walk (R : RotationMap I K) (X : I → M) (i : I) : M :=
  Matrix.of fun a b => ⟨R.walk (fun t => (X t a b).re) i, R.walk (fun t => (X t a b).im) i⟩

omit [DecidableEq n] in
theorem trace_pair (X Y : M) :
    (Xᴴ * Y).trace.re =
      (∑ ab : n × n, (X ab.1 ab.2).re * (Y ab.1 ab.2).re) +
        ∑ ab : n × n, (X ab.1 ab.2).im * (Y ab.1 ab.2).im := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, neg_mul,
    sub_neg_eq_add, Fintype.sum_prod_type, Finset.sum_add_distrib]
  congr 1 <;> exact Finset.sum_comm

theorem matrix_poincare (R : RotationMap I K) (g : ℝ)
    (hGap : R.spectralExpansion ≤ 1 - g) (X : I → M) :
    g * (𝔼 i, ‖X i - mean X‖ ^ 2) ≤
      𝔼 i, ((X i)ᴴ * (X i - walk R X i)).trace.re := by
  have hRe := array_poincare R g hGap (fun i (ab : n × n) => (X i ab.1 ab.2).re)
  have hIm := array_poincare R g hGap (fun i (ab : n × n) => (X i ab.1 ab.2).im)
  simp only [norm_sq_gram, trace_pair, Matrix.sub_apply, Complex.sub_re, Complex.sub_im,
    mean, walk, Matrix.of_apply, ← pow_two, expect_add_distrib]
  linarith only [hRe, hIm]

theorem expander_matrix_poincare (X : I → M) :
    (1 / 360000 : ℝ) * (𝔼 i, ‖X i - mean X‖ ^ 2) ≤
      𝔼 i, ((X i)ᴴ * (X i - walk (RotationMap.expander I) X i)).trace.re :=
  matrix_poincare _ _ (RotationMap.spectralExpansion_expander_le I) X

end Papers.LowTotalDegree.BCSHalting.CVYFullMatrixPoincare
