module

public import Papers.LowTotalDegree.BCSHalting.MatrixAbsolute
public import Papers.LowTotalDegree.RevisedTensor.OuterError
public import Papers.LowTotalDegree.RevisedTensor.OneSidedCheck
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Tactic

/-! The first estimate of (e4): compare the absolute values of stacked columns. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting

open Matrix Finset RevisedTensor
open scoped ComplexOrder MatrixOrder

variable {N : Type*} [Fintype N] [DecidableEq N]

omit [Fintype N] [DecidableEq N] in
def matrixStack (A B : Matrix N N ℂ) : Matrix (N ⊕ N) N ℂ :=
  Matrix.of fun i j => Sum.elim (fun a => A a j) (fun b => B b j) i

omit [DecidableEq N] in
theorem matrixStack_gram (A B : Matrix N N ℂ) :
    (matrixStack A B)ᴴ * matrixStack A B = Aᴴ * A + Bᴴ * B := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, matrixStack, Matrix.of_apply,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Matrix.add_apply]

omit [Fintype N] [DecidableEq N] in
theorem matrixStack_sub (A B C D : Matrix N N ℂ) :
    matrixStack A B - matrixStack C D = matrixStack (A - C) (B - D) := by
  ext (i | i) j <;> rfl

omit [DecidableEq N] in
theorem psd_square_annihilates {U P : Matrix N N ℂ}
    (hU : U.IsHermitian) (h : U * U * P = 0) : U * P = 0 := by
  apply Matrix.conjTranspose_mul_self_eq_zero.mp
  rw [Matrix.conjTranspose_mul, hU.eq, Matrix.mul_assoc Pᴴ U (U * P),
    ← Matrix.mul_assoc U U P, h, Matrix.mul_zero]

omit [DecidableEq N] in
theorem hsSquare_sqrt_triangle (A B : Matrix N N ℂ) :
    √(hsSquare (A + B)) ≤ √(hsSquare A) + √(hsSquare B) := by
  simpa only [Fintype.sum_unique, rectSquare, hsSquare] using
    rectSquare_list_triangle (fun _ : Unit => A) (fun _ : Unit => B)

set_option linter.unusedDecidableInType false in
theorem abstention_root_close {X Y Z P : Matrix N N ℂ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) (hZ : Z.PosSemidef)
    (hP : P.IsHermitian) (hPZ : P * Z = Z) (hZP : Z * P = Z)
    (hstate : X * X = Y * Y + Z * Z) :
    √(hsSquare (X - Y - Z)) ≤ 2 * √(2 : ℝ) * √(hsSquare (P * Y)) := by
  let Q := 1 - P
  have hQ : Q.IsHermitian := Matrix.isHermitian_one.sub hP
  have hQP : Q * Z = 0 := by simp [Q, Matrix.sub_mul, hPZ]
  have hZQ : Z * Q = 0 := by simp [Q, Matrix.mul_sub, hZP]
  let A := matrixStack Y Z
  let B := matrixStack (Y * Q) Z
  let U := CFC.sqrt ((Y * Q)ᴴ * (Y * Q))
  have hU : U.PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have hU2 : U * U = (Y * Q)ᴴ * (Y * Q) :=
    CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self _).nonneg
  have hUZ : U * Z = 0 := psd_square_annihilates hU.isHermitian (by
    rw [hU2, Matrix.mul_assoc _ (Y * Q) Z, Matrix.mul_assoc Y Q Z, hQP, Matrix.mul_zero,
      Matrix.mul_zero])
  have hZU : Z * U = 0 := by
    have hh := congrArg Matrix.conjTranspose hUZ
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero, hU.isHermitian.eq,
      hZ.isHermitian.eq] using hh
  have hA : CFC.sqrt (Aᴴ * A) = X := by
    dsimp only [A]
    rw [matrixStack_gram, hY.isHermitian.eq, hZ.isHermitian.eq, ← hstate,
      CFC.sqrt_mul_self _ hX.nonneg]
  have hB : CFC.sqrt (Bᴴ * B) = U + Z := by
    apply CFC.sqrt_unique _ (hU.add hZ).nonneg
    dsimp only [B]
    rw [matrixStack_gram, hZ.isHermitian.eq]
    simp only [Matrix.mul_add, Matrix.add_mul, hUZ, hZU, hU2, add_zero, zero_add]
  have hcost : rectSquare (A - B) = hsSquare (Y * P) := by
    have he : Y - Y * Q = Y * P := by simp [Q, Matrix.mul_sub]
    dsimp only [A, B]
    rw [matrixStack_sub, he, sub_self, rectSquare, matrixStack_gram]
    simp only [Matrix.conjTranspose_zero, Matrix.zero_mul, add_zero, hsSquare]
  have hb := rectangular_abs_hs_le A B
  rw [hA, hB, hcost] at hb
  have h₁ := (Real.sqrt_le_sqrt hb).trans_eq (Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) _)
  have hy : CFC.sqrt (Yᴴ * Y) = Y := by
    rw [hY.isHermitian.eq, CFC.sqrt_mul_self _ hY.nonneg]
  have hc := rectangular_abs_hs_le (Y * Q) Y
  change hsSquare (U - CFC.sqrt (Yᴴ * Y)) ≤ _ at hc
  have he : Y * Q - Y = -(Y * P) := by simp [Q, Matrix.mul_sub]
  rw [hy, he] at hc
  simp only [rectSquare, Matrix.conjTranspose_neg, neg_mul, mul_neg, neg_neg] at hc
  change hsSquare (U - Y) ≤ 2 * hsSquare (Y * P) at hc
  have h₂ := (Real.sqrt_le_sqrt hc).trans_eq
    (Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) _)
  have ht := hsSquare_sqrt_triangle (X - (U + Z)) (U - Y)
  have hcomb : X - (U + Z) + (U - Y) = X - Y - Z := by abel
  rw [hcomb] at ht
  have hh : hsSquare (Y * P) = hsSquare (P * Y) := by
    unfold hsSquare
    simp only [Matrix.conjTranspose_mul, hP.eq, hY.isHermitian.eq]
    exact congrArg Complex.re (Matrix.trace_mul_comm _ _)
  have hsum := ht.trans (add_le_add h₁ h₂)
  rw [hh] at hsum
  linarith only [hsum]

set_option linter.unusedDecidableInType false in
open scoped Matrix.Norms.L2Operator in
theorem abstention_filter_close {X Y Z P B : Matrix N N ℂ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) (hZ : Z.PosSemidef)
    (hP : P.IsHermitian) (hP2 : P * P = P) (hPZ : P * Z = Z) (hZP : Z * P = Z)
    (hstate : X * X = Y * Y + Z * Z)
    (hB : B.IsHermitian) (hB2 : (B - B * B).PosSemidef) (hBZ : X * B * X = Z * Z) :
    √(hsSquare ((1 - B) * X - Y)) ≤ 5 * √(hsSquare (P * Y)) := by
  let a := hsSquare (P * Y)
  let h := (Z * Z).trace.re
  have hX2 : (X * X).PosSemidef := by
    simpa only [hX.isHermitian.eq] using Matrix.posSemidef_conjTranspose_mul_self X
  have hY2 : (Y * Y).PosSemidef := by
    simpa only [hY.isHermitian.eq] using Matrix.posSemidef_conjTranspose_mul_self Y
  have hZle : (X - Z).PosSemidef := by
    have hs : Z * Z ≤ X * X := by rw [hstate]; exact le_add_of_nonneg_left hY2.nonneg
    have hn := CFC.sqrt_le_sqrt _ _ hs
    rw [CFC.sqrt_mul_self _ hX.nonneg, CFC.sqrt_mul_self _ hZ.nonneg] at hn
    exact (sub_nonneg.mpr hn).posSemidef
  have hpHS (D : Matrix N N ℂ) (hD : D.IsHermitian) :
      hsSquare (P * D) = (P * (D * D)).trace.re := by
    unfold hsSquare
    rw [Matrix.conjTranspose_mul, hP.eq, hD.eq, Matrix.mul_assoc D P (P * D),
      ← Matrix.mul_assoc P P D, hP2, Matrix.trace_mul_comm D, Matrix.mul_assoc]
  have hPX : hsSquare (P * X) = a + h := by
    rw [hpHS X hX.isHermitian, hstate, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
    rw [← Matrix.mul_assoc P Z Z, hPZ, ← hpHS Y hY.isHermitian]
  have hXB : hsSquare (X * B) ≤ h := by
    have hn := Comparison.re_trace_mul_nonneg hB2 hX2
    simp only [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, sub_nonneg] at hn
    unfold hsSquare
    rw [Matrix.conjTranspose_mul, hB.eq, hX.isHermitian.eq]
    have he : (B * X * (X * B)).trace = (B * B * (X * X)).trace := by
      calc
        _ = (B * (X * X) * B).trace := by simp only [Matrix.mul_assoc]
        _ = (B * (B * (X * X))).trace := Matrix.trace_mul_comm _ _
        _ = _ := by rw [← Matrix.mul_assoc]
    rw [he]
    apply hn.trans
    change (B * (X * X)).trace.re ≤ (Z * Z).trace.re
    rw [← hBZ, Matrix.trace_mul_cycle', ← Matrix.mul_assoc]
  have hCross : (((X * B)ᴴ * (P * X)).trace).re = h := by
    simp only [Matrix.conjTranspose_mul, hB.eq, hX.isHermitian.eq]
    rw [Matrix.trace_mul_comm (B * X), Matrix.mul_assoc P X (B * X),
      ← Matrix.mul_assoc X B X, hBZ, ← Matrix.mul_assoc P Z Z, hPZ]
  have hCrossZ : h ≤ (((P * X)ᴴ * Z).trace).re := by
    rw [Matrix.conjTranspose_mul, hP.eq, hX.isHermitian.eq, Matrix.mul_assoc, hPZ]
    have hn := Comparison.re_trace_mul_nonneg hZle hZ
    simp only [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, sub_nonneg] at hn
    exact hn
  have hZmass : hsSquare Z = h := by simp only [hsSquare, hZ.isHermitian.eq, h]
  have h₁ : hsSquare (X * B - P * X) ≤ a := by
    change rectSquare _ ≤ _
    rw [rectSquare_sub_trace, hCross]
    change hsSquare (X * B) + hsSquare (P * X) - 2 * h ≤ a
    linarith only [hXB, hPX]
  have h₂ : hsSquare (P * X - Z) ≤ a := by
    change rectSquare _ ≤ _
    rw [rectSquare_sub_trace]
    change hsSquare (P * X) + hsSquare Z - 2 * _ ≤ a
    linarith only [hPX, hZmass, hCrossZ]
  have h₃ := abstention_root_close hX hY hZ hP hPZ hZP hstate
  have h₄ := hsSquare_sqrt_triangle (X * B - P * X) (P * X - Z)
  rw [show X * B - P * X + (P * X - Z) = X * B - Z by abel] at h₄
  have h₅ := h₄.trans (add_le_add (Real.sqrt_le_sqrt h₁) (Real.sqrt_le_sqrt h₂))
  have hneg : hsSquare (Z - X * B) = hsSquare (X * B - Z) := by
    rw [← neg_sub (X * B) Z]
    simp only [hsSquare, Matrix.conjTranspose_neg, neg_mul, mul_neg, neg_neg]
  have h₆ := hsSquare_sqrt_triangle (X - Y - Z) (Z - X * B)
  have he : X - Y - Z + (Z - X * B) = X * (1 - B) - Y := by
    rw [Matrix.mul_sub, Matrix.mul_one]
    abel
  rw [he, hneg] at h₆
  have hsum := h₆.trans (add_le_add h₃ h₅)
  have heq : hsSquare ((1 - B) * X - Y) = hsSquare (X * (1 - B) - Y) := by
    have hh := rectSquare_adjoint (X * (1 - B) - Y)
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_one,
      hB.eq, hX.isHermitian.eq, hY.isHermitian.eq] at hh
    exact hh
  rw [heq]
  have hconst : 2 * √(2 : ℝ) ≤ 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)]
  have hmul := mul_le_mul_of_nonneg_right hconst (Real.sqrt_nonneg a)
  linarith only [hsum, hmul]

end Papers.LowTotalDegree.BCSHalting
