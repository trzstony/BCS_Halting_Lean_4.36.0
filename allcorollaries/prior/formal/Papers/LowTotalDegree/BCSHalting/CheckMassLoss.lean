module

public import Papers.LowTotalDegree.BCSHalting.IndependentCheck
import Mathlib.Tactic

/-! Sharp mass loss for the full list in main.tex §3, before dropping off-diagonal
indices. The bound uses two marginal caps and the defect of the sum of Grams. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting
open Matrix Finset RevisedTensor
open scoped ComplexOrder MatrixOrder

variable {N A I : Type*} [Fintype N] [DecidableEq N] [Fintype A] [Fintype I]

private theorem gram_left_mass_loss (L : A → Matrix N N ℂ) (W : I → Matrix N N ℂ)
    (ρ : Matrix N N ℂ) (hL : (1 - ∑ a, (L a)ᴴ * L a).PosSemidef)
    (hW : (ρ - ∑ i, W i * (W i)ᴴ).PosSemidef) :
    (∑ i, rectSquare (W i)) - (∑ i, ∑ a, rectSquare (L a * W i)) ≤
      ((1 - ∑ a, (L a)ᴴ * L a) * ρ).trace.re := by
  let D : Matrix N N ℂ := 1 - ∑ a, (L a)ᴴ * L a
  have he (i : I) :
      rectSquare (W i) - ∑ a, rectSquare (L a * W i) =
        (D * (W i * (W i)ᴴ)).trace.re := by
    rw [left_gram_collapse]
    simp only [D, Matrix.sub_mul, Matrix.one_mul,
      Matrix.trace_sub, Complex.sub_re, rectSquare]
    congr 1
    · exact congrArg Complex.re (Matrix.trace_mul_comm _ _)
    · rw [Matrix.mul_assoc (W i)ᴴ, Matrix.trace_mul_comm (W i)ᴴ, Matrix.mul_assoc]
  rw [← sum_sub_distrib]
  simp_rw [he]
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum]
  have h := Comparison.re_trace_mul_nonneg hL hW
  change 0 ≤ (D * (ρ - ∑ i, W i * (W i)ᴴ)).trace.re at h
  simpa only [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, sub_nonneg] using h

private theorem gram_transformed_right_cap (L : A → Matrix N N ℂ) (W : I → Matrix N N ℂ)
    (ρ : Matrix N N ℂ) (hL : (1 - ∑ a, (L a)ᴴ * L a).PosSemidef)
    (hW : (ρ - ∑ i, (W i)ᴴ * W i).PosSemidef) :
    (ρ - ∑ z : I × A, (L z.2 * W z.1)ᴴ * (L z.2 * W z.1)).PosSemidef := by
  have hh (i : I) :
      ((W i)ᴴ * W i - ∑ a, (L a * W i)ᴴ * (L a * W i)).PosSemidef := by
    simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.conjTranspose_mul,
      Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc] using
      hL.conjTranspose_mul_mul_same (W i)
  rw [Fintype.sum_prod_type]
  have h := Matrix.posSemidef_sum univ (fun i _ => hh i)
  rw [sum_sub_distrib] at h
  convert hW.add h using 1
  abel

theorem independent_mass_loss (L : A → Matrix N N ℂ) (W : I → Matrix N N ℂ)
    (ρ : Matrix N N ℂ) (hL : (1 - ∑ a, (L a)ᴴ * L a).PosSemidef)
    (hl : (ρ - ∑ i, W i * (W i)ᴴ).PosSemidef)
    (hr : (ρ - ∑ i, (W i)ᴴ * W i).PosSemidef) :
    (∑ i, rectSquare (W i)) -
      (∑ i, ∑ a, ∑ b, rectSquare (L a * W i * (L b)ᴴ)) ≤
      2 * ((1 - ∑ a, (L a)ᴴ * L a) * ρ).trace.re := by
  let V (z : I × A) := (L z.2 * W z.1)ᴴ
  have hv : (ρ - ∑ z, V z * (V z)ᴴ).PosSemidef := by
    simpa only [V, Matrix.conjTranspose_conjTranspose] using
      gram_transformed_right_cap L W ρ hL hr
  have h₁ := gram_left_mass_loss L W ρ hL hl
  have h₂ := gram_left_mass_loss L V ρ hL hv
  have he (i : I) (a b : A) : rectSquare (L b * V (i, a)) =
      rectSquare (L a * W i * (L b)ᴴ) := by
    rw [← rectSquare_adjoint (L b * V (i, a)), Matrix.conjTranspose_mul]
    simp only [V, Matrix.conjTranspose_conjTranspose]
  simp only [Fintype.sum_prod_type, he] at h₂
  change (∑ i, ∑ a, rectSquare ((L a * W i)ᴴ)) -
    ∑ i, ∑ a, ∑ b, rectSquare (L a * W i * (L b)ᴴ) ≤ _ at h₂
  simp only [rectSquare_adjoint] at h₂
  linarith only [h₁, h₂]

end Papers.LowTotalDegree.BCSHalting
