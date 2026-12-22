module

public import Papers.LowTotalDegree.BCSHalting.ALTPartitionStretch
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic

/-! The coordinate derivative of the actual log Gram determinant. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTStretchLogDet

open Matrix ALTStretchProjection ALTTraceCoverage ALTPartitionStretch
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Polynomial

variable {n : Type} [Fintype n] [DecidableEq n]

local notation "Mat" => Matrix n n ℂ

def stretchMultiplier (E : Mat) (a : ℝ) : Mat := 1 + (a - 1) • E

theorem stretchMultiplier_mul (E : Mat) (hE : E * E = E) (a b : ℝ) :
    stretchMultiplier E a * stretchMultiplier E b = stretchMultiplier E (a * b) := by
  unfold stretchMultiplier
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    smul_mul_smul_comm, hE]
  rw [add_assoc 1, ← add_smul, ← add_smul]
  congr 2
  ring

omit [Fintype n] in
theorem stretchMultiplier_hermitian (E : Mat) (hE : Eᴴ = E) (a : ℝ) :
    (stretchMultiplier E a)ᴴ = stretchMultiplier E a := by
  simp [stretchMultiplier, hE]

theorem stretch_composition (t : ℝ) (E Y : Mat) (hE : E * E = E) (x y : ℝ) :
    stretch t E (stretch t E Y x) y = stretch t E Y (x + y) := by
  change stretchMultiplier E (Real.exp (t * y)) * (stretchMultiplier E (Real.exp (t * x)) * Y) =
    stretchMultiplier E (Real.exp (t * (x + y))) * Y
  rw [← Matrix.mul_assoc, stretchMultiplier_mul E hE, mul_comm (Real.exp (t * y)),
    ← Real.exp_add, ← mul_add]

theorem stretch_gram (P E Y : Mat) (hE : Eᴴ = E) (hE₂ : E * E = E) (t x : ℝ) :
    ALTStretchProjection.gram P (stretch t E Y x) = ALTStretchProjection.gram P Y +
      (Real.exp (2 * t * x) - 1) • (Yᴴ * E * Y) := by
  let a := Real.exp (t * x)
  have ha : a * a = Real.exp (2 * t * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  change (stretchMultiplier E a * Y)ᴴ * (stretchMultiplier E a * Y) + (1 - P) = _
  rw [Matrix.conjTranspose_mul, stretchMultiplier_hermitian E hE]
  have h :
      (Yᴴ * stretchMultiplier E a) * (stretchMultiplier E a * Y) =
        Yᴴ * (stretchMultiplier E a * stretchMultiplier E a) * Y := by noncomm_ring
  rw [h, stretchMultiplier_mul E hE₂, ha]
  unfold stretchMultiplier ALTStretchProjection.gram
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, mul_smul_comm, smul_mul_assoc]
  abel

theorem det_complex_pos (A : Mat) (hA : A.PosDef) : 0 < A.det := by
  rw [hA.isHermitian.det_eq_prod_eigenvalues]
  apply Finset.prod_pos
  intro i _
  apply Complex.pos_iff.mpr
  exact ⟨hA.eigenvalues_pos i, by simp⟩

theorem det_re_pos (A : Mat) (hA : A.PosDef) : 0 < A.det.re :=
  (Complex.pos_iff.mp (det_complex_pos A hA)).1

theorem det_perturbation (A B : Mat) (hA : IsUnit A) :
    HasDerivAt (fun x : ℝ => (A + x • B).det.re)
      ((A.det * (Ring.inverse A * B).trace).re) 0 := by
  let M := Ring.inverse A * B
  let D := Matrix.det (1 + (Polynomial.X : ℂ[X]) • M.map Polynomial.C)
  have hD : D.derivative.eval 0 = trace M := Matrix.derivative_det_one_add_X_smul M
  let Q := Polynomial.C A.det * D
  have hQ : Q.derivative.eval 0 = A.det * trace M := by simp [Q, hD]
  have hh := (Q.hasDerivAt (0 : ℂ)).real_of_complex (z := 0)
  rw [hQ] at hh
  convert hh using 1
  ext x
  change (A + x • B).det.re = (Q.eval (x : ℂ)).re
  have hMul : A * (1 + x • M) = A + x • B := by
    rw [Matrix.mul_add, Matrix.mul_one, mul_smul_comm]
    unfold M
    rw [← Matrix.mul_assoc A, Ring.mul_inverse_cancel _ hA, Matrix.one_mul]
  have hEval : D.eval (x : ℂ) = (1 + x • M).det := by
    unfold D
    change Polynomial.evalRingHom (x : ℂ) (Matrix.det _) = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    by_cases hij : i = j <;>
      simp [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
        Complex.real_smul, hij] <;> ring
  simp only [← hMul, Matrix.det_mul, Q, Polynomial.eval_mul, Polynomial.eval_C, hEval]


theorem stretch_logdet_deriv (P E Y : Mat) (hE : Eᴴ = E) (hE₂ : E * E = E)
    (t x : ℝ) (hG : (ALTStretchProjection.gram P (stretch t E Y x)).PosDef) :
    HasDerivAt (fun y => Real.log ((ALTStretchProjection.gram P (stretch t E Y y)).det.re))
      (2 * t * traceR (E * rangeProjection P (stretch t E Y x))) x := by
  let Z := stretch t E Y x
  let G := ALTStretchProjection.gram P Z
  let c (y : ℝ) := Real.exp (2 * t * (y - x)) - 1
  have h0 : c x = 0 := by simp [c]
  have hc₁ : HasDerivAt c (2 * t) x := by
    have h := ((hasDerivAt_id x).sub_const x).const_mul (2 * t)
    have h' := (h.exp).sub_const 1
    simpa [c] using h'
  have hBase := det_perturbation G (Zᴴ * E * Z) hG.isUnit
  rw [← h0] at hBase
  have hDet := hBase.comp x hc₁
  have hFun (y : ℝ) :
      G + c y • (Zᴴ * E * Z) = ALTStretchProjection.gram P (stretch t E Y y) := by
    rw [← stretch_gram P E Z hE hE₂ t (y - x), stretch_composition t E Y hE₂ x]
    congr 2
    ring
  simp only [Function.comp_def, hFun] at hDet
  have hPos := det_re_pos G hG
  have hLog := hDet.log hPos.ne'
  have hTr : (Ring.inverse G * (Zᴴ * E * Z)).trace = (E * rangeProjection P Z).trace := by
    unfold rangeProjection
    change _ = (E * (Z * Ring.inverse G * Zᴴ)).trace
    rw [← Matrix.mul_assoc E, Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
    congr 1
    noncomm_ring
  have hReal : G.det = (G.det.re : ℂ) :=
    Complex.ext (by simp) (by simpa only [Complex.ofReal_im] using
      (Complex.pos_iff.mp (det_complex_pos G hG)).2.symm)
  rw [hTr, hReal] at hLog
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hLog
  convert hLog using 1
  change (2 * t) * traceR (E * rangeProjection P Z) = _
  have he : (G.det.re * traceR (E * rangeProjection P Z)) * (2 * t) =
      (2 * t * traceR (E * rangeProjection P Z)) * G.det.re := by ring
  change _ = G.det.re * traceR (E * rangeProjection P Z) * (2 * t) / G.det.re
  rw [he, mul_div_cancel_right₀ _ hPos.ne']

end Papers.LowTotalDegree.BCSHalting.ALTStretchLogDet
