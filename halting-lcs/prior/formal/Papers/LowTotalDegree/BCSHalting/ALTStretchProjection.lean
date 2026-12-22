module

public import Papers.LowTotalDegree.BCSHalting.ALTResolventPotentialDerivative
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! Actual smooth range projection of a stretched partial isometry.
Rectangular operators can be represented as corners of this square matrix
calculation without changing the trace. This is the derivative in ALT (3.8). -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTStretchProjection

open Matrix ContinuousLinearMap ALTResolventDerivative ALTResolventPotentialDerivative
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ALTResolventDerivative

variable {n : Type} [Fintype n] [DecidableEq n]

local notation "Mat" => Matrix n n ℂ

def gram (P Y : Mat) : Mat := Yᴴ * Y + (1 - P)

def rangeProjection (P Y : Mat) : Mat := Y * Ring.inverse (gram P Y) * Yᴴ

theorem gram_inv_mul_compl (P Y : Mat) (hYP : Y * P = Y) (hP₂ : P * P = P)
    (hG : IsUnit (gram P Y)) : Ring.inverse (gram P Y) * (1 - P) = 1 - P := by
  have h : gram P Y * (1 - P) = 1 - P := by
    unfold gram
    rw [Matrix.add_mul, Matrix.mul_assoc Yᴴ, Matrix.mul_sub Y, hYP, Matrix.mul_one, sub_self,
      Matrix.mul_zero, zero_add]
    calc
      _ = 1 - P - P + P * P := by noncomm_ring
      _ = _ := by rw [hP₂]; abel
  exact (Ring.inverse_mul_eq_iff_eq_mul _ _ _ hG).2 h.symm

theorem gram_inv_mul_coGram (P Y : Mat) (hYP : Y * P = Y) (hP₂ : P * P = P)
    (hG : IsUnit (gram P Y)) : Ring.inverse (gram P Y) * (Yᴴ * Y) = P := by
  have h  := Ring.inverse_mul_cancel _ hG
  conv_lhs at h => rw [show gram P Y = Yᴴ * Y + (1 - P) from rfl, Matrix.mul_add]
  change Ring.inverse (gram P Y) * (Yᴴ * Y) + Ring.inverse (gram P Y) * (1 - P) = 1 at h
  rw [gram_inv_mul_compl P Y hYP hP₂ hG] at h
  calc
    _ = Ring.inverse (gram P Y) * (Yᴴ * Y) + (1 - P) - (1 - P) := by abel
    _ = P := by rw [h]; abel

theorem rangeProjection_isProj (P Y : Mat) (hP : Pᴴ = P) (hYP : Y * P = Y)
    (hP₂ : P * P = P) (hG : IsUnit (gram P Y)) :
    (rangeProjection P Y)ᴴ = rangeProjection P Y ∧
      rangeProjection P Y * rangeProjection P Y = rangeProjection P Y := by
  let R := Ring.inverse (gram P Y)
  have hR : Rᴴ = R := by
    change star (Ring.inverse (gram P Y)) = Ring.inverse (gram P Y)
    rw [← Ring.inverse_star]
    congr 1
    change (gram P Y)ᴴ = gram P Y
    simp only [gram, Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one, hP]
  constructor
  · unfold rangeProjection
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hR, Matrix.mul_assoc]
  · change (Y * R * Yᴴ) * (Y * R * Yᴴ) = Y * R * Yᴴ
    have hc : R * (Yᴴ * Y) = P := gram_inv_mul_coGram P Y hYP hP₂ hG
    calc
      _ = Y * (R * (Yᴴ * Y)) * R * Yᴴ := by noncomm_ring
      _ = _ := by rw [hc, hYP]

theorem rangeProjection_trace (P Y : Mat) (hYP : Y * P = Y) (hP₂ : P * P = P)
    (hG : IsUnit (gram P Y)) :
    Matrix.trace (rangeProjection P Y) = Matrix.trace P := by
  change Matrix.trace ((Y * Ring.inverse (gram P Y)) * Yᴴ) = _
  rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm (Yᴴ * Y), gram_inv_mul_coGram P Y hYP hP₂ hG]

theorem inverse_hasDerivAt (G : ℝ → Mat) (G' : Mat) (x : ℝ)
    (h : HasDerivAt G G' x) (hU : IsUnit (G x)) :
    HasDerivAt (fun y => Ring.inverse (G y))
      (-(Ring.inverse (G x) * G' * Ring.inverse (G x))) x := by
  obtain ⟨u, hu⟩ := hU
  have hi := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [hu] at hi
  have hd := hi.comp_hasDerivAt x h
  simpa only [Function.comp_def, neg_apply, mulLeftRight_apply, ← Ring.inverse_unit u, hu] using hd

def stretch (t : ℝ) (E Y : Mat) (x : ℝ) : Mat :=
  (1 + (Real.exp (t * x) - 1) • E) * Y

theorem stretch_hasDerivAt (t : ℝ) (E Y : Mat) (hE₂ : E * E = E) (x : ℝ) :
    HasDerivAt (stretch t E Y) (t • (E * stretch t E Y x)) x := by
  have hr : HasDerivAt (fun y : ℝ => Real.exp (t * y) - 1) (t * Real.exp (t * x)) x := by
    have h := ((Real.hasDerivAt_exp (t * x)).comp x ((hasDerivAt_id x).const_mul t)).sub_const 1
    simpa only [Function.comp_apply, id_eq, mul_one, one_mul, mul_comm t] using h
  have hd := ((hr.smul_const E).const_add (1 : Mat)).mul_const Y
  have hProd : E * (1 + (Real.exp (t * x) - 1) • E) = Real.exp (t * x) • E := by
    rw [Matrix.mul_add, Matrix.mul_one, mul_smul_comm, hE₂]
    conv_lhs => lhs; rw [← one_smul ℝ E]
    rw [← add_smul]
    congr 1
    ring
  have hn : t • (E * stretch t E Y x) = (t * Real.exp (t * x)) • E * Y := by
    unfold stretch
    rw [← Matrix.mul_assoc, hProd, smul_mul_assoc, smul_smul, smul_mul_assoc]
  rw [hn]
  exact hd

theorem rangeProjection_hasDerivAt (P E : Mat) (hE : Eᴴ = E) (t x : ℝ) (Y : ℝ → Mat)
    (hY : HasDerivAt Y (t • (E * Y x)) x) (hG : IsUnit (gram P (Y x))) :
    HasDerivAt (fun y => rangeProjection P (Y y))
      (t • (E * rangeProjection P (Y x) + rangeProjection P (Y x) * E -
        (2 : ℝ) • (rangeProjection P (Y x) * E * rangeProjection P (Y x)))) x := by
  let A := Y x
  let R := Ring.inverse (gram P A)
  let p := rangeProjection P A
  have hY' : HasDerivAt (fun y => (Y y)ᴴ) (t • (Aᴴ * E)) x := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, star_trivial,
      Matrix.conjTranspose_mul, hE, A] using hY.star
  have hGr : HasDerivAt (fun y => gram P (Y y)) ((2 * t) • (Aᴴ * E * A)) x := by
    have h := (hY'.mul hY).add_const (1 - P)
    change HasDerivAt (fun y => gram P (Y y)) ((t • (Aᴴ * E)) * A + Aᴴ * (t • (E * A))) x at h
    simpa only [smul_mul_assoc, mul_smul_comm, ← Matrix.mul_assoc, ← add_smul, two_mul] using h
  have hInv := inverse_hasDerivAt (fun y => gram P (Y y)) _ x hGr hG
  have h := (hY.mul hInv).mul hY'
  change HasDerivAt (fun y => rangeProjection P (Y y))
    (((t • (E * A)) * R + A * (-(R * ((2 * t) • (Aᴴ * E * A)) * R))) * Aᴴ +
    A * R * (t • (Aᴴ * E))) x at h
  convert h using 1
  change t • (E * p + p * E - (2 : ℝ) • (p * E * p)) = _
  have hA : E * p = E * A * R * Aᴴ := by unfold p rangeProjection R; noncomm_ring
  have hB : p * E = A * R * (Aᴴ * E) := by unfold p rangeProjection R; noncomm_ring
  have hC : p * E * p = A * (R * (Aᴴ * E * A) * R) * Aᴴ := by
    unfold p rangeProjection R
    noncomm_ring
  rw [hC, hA, hB]
  simp only [smul_add, smul_smul, Matrix.add_mul, smul_mul_assoc, mul_smul_comm,
    Matrix.mul_neg, Matrix.neg_mul, smul_neg, ← Matrix.mul_assoc, sub_eq_add_neg]
  ring_nf
  abel

end Papers.LowTotalDegree.BCSHalting.ALTStretchProjection
