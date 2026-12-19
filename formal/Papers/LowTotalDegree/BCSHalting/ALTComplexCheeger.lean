module

public import Papers.LowTotalDegree.BCSHalting.ALTSpectralCheeger
public import Papers.LowTotalDegree.BCSHalting.ALTTracialEnergy
import Mathlib.Tactic

/-! Real and imaginary parts preserve the exact constant when lifting the
Hermitian ALT Cheeger estimate to all matrices. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTComplexCheeger

open Matrix Round ALTNormalizedCoarea ALTMatrixCoarea ALTSpectralCheeger
open ALTMatrixSmoothing ALTTracialEnergy PolarCornerError
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius

variable {d k : Type} [Fintype d] [DecidableEq d] [Fintype k]
local notation "M" => Matrix d d ℂ

def rePart (X : M) : M := (1 / 2 : ℝ) • (X + Xᴴ)
def imPart (X : M) : M := (1 / 2 : ℝ) • ((-Complex.I) • (X - Xᴴ))

omit [Fintype d] [DecidableEq d] in
theorem rePart_hermitian (X : M) : (rePart X).IsHermitian := by
  change (rePart X)ᴴ = _
  unfold rePart
  simp only [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_add,
    Matrix.conjTranspose_conjTranspose, add_comm]

omit [Fintype d] [DecidableEq d] in
theorem imPart_hermitian (X : M) : (imPart X).IsHermitian := by
  change (imPart X)ᴴ = _
  unfold imPart
  rw [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_smul,
    show star (-Complex.I) = Complex.I by simp, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_conjTranspose, show Xᴴ - X = -(X - Xᴴ) by abel, smul_neg, neg_smul]

omit [Fintype d] [DecidableEq d] in
theorem decomposition (X : M) : rePart X + Complex.I • imPart X = X := by
  have h : Complex.I • imPart X = (1 / 2 : ℝ) • (X - Xᴴ) := by
    unfold imPart
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
    congr 1
    calc
      _ = ((↑(1 / 2 : ℝ)) : ℂ) * (Complex.I * (-Complex.I)) := mul_left_comm _ _ _
      _ = _ := by simp [mul_neg, Complex.I_mul_I]
  rw [h]
  unfold rePart
  module

omit [DecidableEq d] in
theorem trace_mul_hermitian_im (A B : M) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (Matrix.trace (A * B)).im = 0 := by
  have h := congrArg Complex.im (Matrix.trace_conjTranspose (A * B))
  rw [Matrix.conjTranspose_mul, hA.eq, hB.eq, Matrix.trace_mul_comm B A] at h
  simp only [Complex.star_def, Complex.conj_im] at h
  linarith only [h]

omit [DecidableEq d] in
theorem trace_hermitian_im (A : M) (hA : A.IsHermitian) : A.trace.im = 0 := by
  have h := congrArg Complex.im (Matrix.trace_conjTranspose A)
  rw [hA.eq] at h
  simp only [Complex.star_def, Complex.conj_im] at h
  linarith only [h]

theorem norm_sq_parts (A B : M) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ‖A + Complex.I • B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
  rw [← sub_neg_eq_add, square_difference, norm_neg, norm_smul, Complex.norm_I, one_mul]
  have hCross : (Matrix.trace ((-(Complex.I • B))ᴴ * A)).re = 0 := by
    rw [Matrix.conjTranspose_neg, Matrix.conjTranspose_smul, hB.eq,
      show star Complex.I = -Complex.I by simp, Matrix.neg_mul, smul_mul_assoc,
      Matrix.trace_neg, Matrix.trace_smul, Complex.neg_re, smul_eq_mul, neg_mul,
      Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im, trace_mul_hermitian_im B A hB hA]
    ring
  rw [hCross, mul_zero, sub_zero]

theorem conj_difference_hermitian (u : unitary M) (X : M) (hX : X.IsHermitian) :
    (conjMap u X - X).IsHermitian := by
  change (conjMap u X - X)ᴴ = _
  rw [conjMap_apply, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hX.eq, Matrix.mul_assoc]

theorem energy_sq_parts (U : k → unitary M) (A B : M)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    normalizedEnergy U (A + Complex.I • B) = normalizedEnergy U A + normalizedEnergy U B := by
  unfold normalizedEnergy energy
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [comm_norm_eq_conj, map_add, map_smul]
  have h : conjMap (U j) A + Complex.I • conjMap (U j) B - (A + Complex.I • B) =
      (conjMap (U j) A - A) + Complex.I • (conjMap (U j) B - B) := by rw [smul_sub]; abel
  rw [h, norm_sq_parts _ _ (conj_difference_hermitian (U j) A hA)
    (conj_difference_hermitian (U j) B hB)]

def scalarTrace (X : M) : ℂ := X.trace / Fintype.card d

omit [DecidableEq d] in
theorem scalarTrace_of_hermitian (X : M) (hX : X.IsHermitian) :
    scalarTrace X = ↑(normalizedTrace X) := by
  unfold scalarTrace normalizedTrace
  rw [Complex.ofReal_div, Complex.ofReal_natCast]
  congr 1
  exact Complex.ext rfl (by rw [trace_hermitian_im X hX, Complex.ofReal_im])

theorem centered_parts (A B : M) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A + Complex.I • B) - scalarTrace (A + Complex.I • B) • (1 : M) =
      (A - normalizedTrace A • (1 : M)) + Complex.I • (B - normalizedTrace B • (1 : M)) := by
  have h : scalarTrace (A + Complex.I • B) = ↑(normalizedTrace A) +
      Complex.I * ↑(normalizedTrace B) := by
    rw [← scalarTrace_of_hermitian A hA, ← scalarTrace_of_hermitian B hB]
    unfold scalarTrace
    rw [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, add_div, mul_div_assoc]
  rw [h]
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), add_smul, mul_smul, smul_sub]
  abel

theorem complex_gap [Nonempty d] [Nonempty k] (U : k → unitary M) (c : ℝ) (hc : 0 ≤ c)
    (h : ProjectionExpansion U c) (X : M) :
    c ^ 2 * (‖X - scalarTrace X • (1 : M)‖ ^ 2 / Fintype.card d) ≤ normalizedEnergy U X := by
  let A := rePart X
  let B := imPart X
  have hA : A.IsHermitian := rePart_hermitian X
  have hB : B.IsHermitian := imPart_hermitian X
  have hA' : (A - normalizedTrace A • (1 : M)).IsHermitian := by
    change (A - normalizedTrace A • (1 : M))ᴴ = _
    rw [Matrix.conjTranspose_sub, hA.eq, Matrix.conjTranspose_smul, star_trivial,
      Matrix.conjTranspose_one]
  have hB' : (B - normalizedTrace B • (1 : M)).IsHermitian := by
    change (B - normalizedTrace B • (1 : M))ᴴ = _
    rw [Matrix.conjTranspose_sub, hB.eq, Matrix.conjTranspose_smul, star_trivial,
      Matrix.conjTranspose_one]
  have hx : A + Complex.I • B = X := decomposition X
  rw [← hx, centered_parts A B hA hB, norm_sq_parts _ _ hA' hB',
    energy_sq_parts U A B hA hB, add_div, mul_add]
  exact add_le_add (hermitian_gap U c hc h A hA) (hermitian_gap U c hc h B hB)

end Papers.LowTotalDegree.BCSHalting.ALTComplexCheeger
