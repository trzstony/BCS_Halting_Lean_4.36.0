module

public import Papers.LowTotalDegree.GridOrderedM3
import Mathlib.Tactic

/-! Passing the original-space variation statement through an actual support
inclusion does not change either the disagreement array or the defect. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset RevisedTensor
open scoped BigOperators ComplexOrder MatrixOrder

variable {A N B G Q I : Type} [Fintype A] [Fintype N] [Fintype B]
  [Fintype G] [Fintype Q] [Fintype I]

omit [Fintype A] [Fintype Q] [Fintype G] in
/-- The lifted entry list is dominated by the very same residual, hence
by the ambient state's two caps. -/
theorem grid_lift_support_caps [DecidableEq B]
    (J : Matrix N B ℂ) (hJ : Jᴴ * J = 1)
    {X : Matrix N N ℂ} {Z : Matrix B B ℂ}
    (hcap : (X * X - J * (Z * Z) * Jᴴ).PosSemidef)
    (W : I → Matrix B B ℂ)
    (hl : (Z * Z - ∑ i, W i * (W i)ᴴ).PosSemidef)
    (hr : (Z * Z - ∑ i, (W i)ᴴ * W i).PosSemidef) :
    let U i := J * W i * Jᴴ
    (X * X - ∑ i, U i * (U i)ᴴ).PosSemidef ∧
    (X * X - ∑ i, (U i)ᴴ * U i).PosSemidef := by
  let U i := J * W i * Jᴴ
  have hu (i : I) : (U i)ᴴ = J * (W i)ᴴ * Jᴴ := by
    simp only [U, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hprod (Y T : Matrix B B ℂ) :
      J * Y * Jᴴ * (J * T * Jᴴ) = J * (Y * T) * Jᴴ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Jᴴ J, hJ, Matrix.one_mul]
  constructor
  · change (X * X - ∑ i, U i * (U i)ᴴ).PosSemidef
    have h := hl.mul_mul_conjTranspose_same J
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sum, Matrix.sum_mul] at h
    convert hcap.add h using 1
    simp only [hu, U, hprod]
    abel
  · change (X * X - ∑ i, (U i)ᴴ * U i).PosSemidef
    have h := hr.mul_mul_conjTranspose_same J
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sum, Matrix.sum_mul] at h
    convert hcap.add h using 1
    simp only [hu, U, hprod]
    abel

omit [Fintype I] in
theorem grid_variation_restrict_to_support
    [DecidableEq B]
    (p : Q → ℝ) (M : Q → A → Matrix N N ℂ)
    (J : Matrix N B ℂ) (hJ : Jᴴ * J = 1)
    (V : Q × Q → Matrix (N × G) N ℂ) (f g : Q × Q → G → A)
    {X : Matrix N N ℂ} {Z : Matrix B B ℂ}
    (hcap : (X * X - J * (Z * Z) * Jᴴ).PosSemidef) {m α ε : ℝ}
    (hvar : ∀ {L : Type} [Fintype L] (W : L → Matrix N N ℂ),
      (X * X - ∑ i, W i * (W i)ᴴ).PosSemidef →
      (X * X - ∑ i, (W i)ᴴ * W i).PosSemidef →
      meanHS (fun t i =>
        disagreeMask (fun j : N × G => f t j.2) (V t * W i * (V t)ᴴ) -
        disagreeMask (fun j : N × G => g t j.2) (V t * W i * (V t)ᴴ)) ≤
        √(2 * m * α * (∑ i, blockDefect p M (W i))) + 20 * √ε) :
    ∀ {L : Type} [Fintype L] (W : L → Matrix B B ℂ),
      (Z * Z - ∑ i, W i * (W i)ᴴ).PosSemidef →
      (Z * Z - ∑ i, (W i)ᴴ * W i).PosSemidef →
      meanHS (fun t i =>
        disagreeMask (fun j : N × G => f t j.2) ((V t * J) * W i * (V t * J)ᴴ) -
        disagreeMask (fun j : N × G => g t j.2) ((V t * J) * W i * (V t * J)ᴴ)) ≤
        √(2 * m * α * (∑ i, blockDefect p (fun q a => Jᴴ * M q a * J) (W i))) + 20 * √ε := by
  intro L _ W hl hr
  have hc := grid_lift_support_caps J hJ hcap W hl hr
  have h := hvar (fun i => J * W i * Jᴴ) hc.1 hc.2
  simp only [grid_support_defect J hJ] at h
  simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using h

end Papers.LowTotalDegree.Grid
