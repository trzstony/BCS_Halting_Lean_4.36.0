module

public import Papers.LowTotalDegree.BCSHalting.AbstentionOverlap
public import Papers.LowTotalDegree.RevisedTensor.DilationError
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
import Mathlib.Tactic

/-! Hilbert–Schmidt continuity of the matrix absolute value. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting

open Matrix Finset RevisedTensor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
-- The CFC matrix instances need these decidable equalities to elaborate.
set_option linter.unusedDecidableInType false

variable {N : Type*} [Fintype N] [DecidableEq N]

theorem hermitian_abs_cross_trace (B C : Matrix N N ℂ)
    (hB : B.IsHermitian) (hC : C.IsHermitian) :
    (B * C).trace.re ≤ (CFC.abs B * CFC.abs C).trace.re := by
  let P := posPart B
  let Q := negPart B
  let R := posPart C
  let S := negPart C
  have hB₁ : P - Q = B := CFC.posPart_sub_negPart B hB.isSelfAdjoint
  have hC₁ : R - S = C := CFC.posPart_sub_negPart C hC.isSelfAdjoint
  have hB₂ : P + Q = CFC.abs B := CFC.posPart_add_negPart B hB.isSelfAdjoint
  have hC₂ : R + S = CFC.abs C := CFC.posPart_add_negPart C hC.isSelfAdjoint
  have h₁ := Comparison.re_trace_mul_nonneg (CFC.posPart_nonneg B).posSemidef
    (CFC.negPart_nonneg C).posSemidef
  have h₂ := Comparison.re_trace_mul_nonneg (CFC.negPart_nonneg B).posSemidef
    (CFC.posPart_nonneg C).posSemidef
  change 0 ≤ (P * S).trace.re at h₁
  change 0 ≤ (Q * R).trace.re at h₂
  calc
    _ = ((P - Q) * (R - S)).trace.re := by rw [hB₁, hC₁]
    _ ≤ ((P + Q) * (R + S)).trace.re := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_add,
        Matrix.trace_sub, Complex.add_re, Complex.sub_re]
      linarith only [h₁, h₂]
    _ = _ := by rw [hB₂, hC₂]

theorem hermitian_abs_hs_le (B C : Matrix N N ℂ) (hB : B.IsHermitian) (hC : C.IsHermitian) :
    hsSquare (CFC.abs B - CFC.abs C) ≤ hsSquare (B - C) := by
  have hBa : (CFC.abs B).IsHermitian := (CFC.abs_nonneg B).posSemidef.isHermitian
  have hCa : (CFC.abs C).IsHermitian := (CFC.abs_nonneg C).posSemidef.isHermitian
  have hBs : CFC.abs B * CFC.abs B = B * B := by
    simpa only [Matrix.star_eq_conjTranspose, hB.eq] using CFC.abs_mul_abs B
  have hCs : CFC.abs C * CFC.abs C = C * C := by
    simpa only [Matrix.star_eq_conjTranspose, hC.eq] using CFC.abs_mul_abs C
  have h₁ := hermitian_abs_cross_trace B C hB hC
  have h₂ := hermitian_abs_cross_trace C B hC hB
  simp only [hsSquare, Matrix.conjTranspose_sub, hB.eq, hC.eq, hBa.eq, hCa.eq,
    Matrix.mul_sub, Matrix.sub_mul, hBs, hCs, Matrix.trace_sub, Complex.sub_re]
  linarith only [h₁, h₂]

variable {H : Type*} [Fintype H]

omit [Fintype N] [DecidableEq N] [Fintype H] in
def hermitianDilation (B : Matrix H N ℂ) : Matrix (H ⊕ N) (H ⊕ N) ℂ :=
  Matrix.fromBlocks 0 B Bᴴ 0

omit [Fintype N] [DecidableEq N] [Fintype H] in
theorem hermitianDilation_hermitian (B : Matrix H N ℂ) : (hermitianDilation B).IsHermitian := by
  change (Matrix.fromBlocks 0 B Bᴴ 0)ᴴ = _
  simp only [hermitianDilation, Matrix.fromBlocks_conjTranspose, conjTranspose_zero,
    Matrix.conjTranspose_conjTranspose]

omit [DecidableEq N] in
theorem block_trace (A : Matrix H H ℂ) (B : Matrix H N ℂ) (C : Matrix N H ℂ)
    (D : Matrix N N ℂ) : (Matrix.fromBlocks A B C D).trace = A.trace + D.trace := by
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₂₂]

omit [Fintype H] [Fintype N] in
theorem block_diagonal_psd [Finite H] [Finite N] [DecidableEq H]
    {A : Matrix H H ℂ} {D : Matrix N N ℂ}
    (hA : A.PosSemidef) (hD : D.PosSemidef) : (Matrix.fromBlocks A 0 0 D).PosSemidef := by
  let _ := Fintype.ofFinite H
  let _ := Fintype.ofFinite N
  let U := CFC.sqrt A
  let V := CFC.sqrt D
  let X := Matrix.fromBlocks U 0 0 V
  have hU : U.IsHermitian := (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have hV : V.IsHermitian := (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have hn := Matrix.posSemidef_conjTranspose_mul_self X
  have he : Xᴴ * X = Matrix.fromBlocks A 0 0 D := by
    simp only [X, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero, hU.eq, hV.eq,
      Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [CFC.sqrt_mul_sqrt_self _ hA.nonneg, CFC.sqrt_mul_sqrt_self _ hD.nonneg]
  rwa [he] at hn

theorem abs_hermitianDilation [DecidableEq H] (B : Matrix H N ℂ) :
    CFC.abs (hermitianDilation B) =
      Matrix.fromBlocks (CFC.sqrt (B * Bᴴ)) 0 0 (CFC.sqrt (Bᴴ * B)) := by
  unfold CFC.abs
  rw [Matrix.star_eq_conjTranspose, (hermitianDilation_hermitian B).eq]
  apply CFC.sqrt_unique
  · simp only [hermitianDilation, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      zero_add, add_zero]
    rw [CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_self_mul_conjTranspose B).nonneg,
      CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self B).nonneg]
  · exact (block_diagonal_psd (CFC.sqrt_nonneg _).posSemidef
      (CFC.sqrt_nonneg _).posSemidef).nonneg

omit [DecidableEq N] in
theorem hermitianDilation_hs (B : Matrix H N ℂ) :
    hsSquare (hermitianDilation B) = 2 * rectSquare B := by
  rw [hsSquare, (hermitianDilation_hermitian B).eq]
  simp only [hermitianDilation,
    Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero,
    block_trace, Matrix.trace_mul_comm B Bᴴ, Complex.add_re, rectSquare, two_mul]

omit [Fintype N] [DecidableEq N] [Fintype H] in
theorem block_difference (A A' : Matrix H H ℂ) (B B' : Matrix H N ℂ)
    (C C' : Matrix N H ℂ) (D D' : Matrix N N ℂ) :
    Matrix.fromBlocks A B C D - Matrix.fromBlocks A' B' C' D' =
      Matrix.fromBlocks (A - A') (B - B') (C - C') (D - D') := by
  ext (i | i) (j | j) <;> rfl

omit [DecidableEq N] in
theorem block_diagonal_hs (A : Matrix H H ℂ) (B : Matrix N N ℂ) :
    hsSquare (Matrix.fromBlocks A 0 0 B) = hsSquare A + hsSquare B := by
  simp only [hsSquare, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
    Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    block_trace, Complex.add_re]

theorem rectangular_abs_hs_le [DecidableEq H] (B C : Matrix H N ℂ) :
    hsSquare (CFC.sqrt (Bᴴ * B) - CFC.sqrt (Cᴴ * C)) ≤ 2 * rectSquare (B - C) := by
  have hd := hermitian_abs_hs_le (hermitianDilation B) (hermitianDilation C)
    (hermitianDilation_hermitian B) (hermitianDilation_hermitian C)
  have he : hermitianDilation B - hermitianDilation C = hermitianDilation (B - C) := by
    simp only [hermitianDilation, block_difference, sub_self, Matrix.conjTranspose_sub]
  rw [abs_hermitianDilation, abs_hermitianDilation, block_difference, sub_self, sub_self,
    block_diagonal_hs, he, hermitianDilation_hs] at hd
  exact (le_add_of_nonneg_left (hsSquare_nonneg _)).trans hd

end Papers.LowTotalDegree.BCSHalting
