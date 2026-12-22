module

public import Papers.LowTotalDegree.BCSHalting.ALTStretchProjection
public import Papers.LowTotalDegree.BCSHalting.ALTTraceCoverage
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-! The trace drift and the exact one-coordinate integration-by-parts
identity for the random-stretch proof of ALT Lemma 3.4. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTStretchTrace

open Matrix ALTStretchProjection ALTTraceCoverage ALTResolventDerivative
open ALTResolventPotentialDerivative intervalIntegral MeasureTheory
open scoped Matrix.Norms.L2Operator ALTResolventDerivative ComplexOrder MatrixOrder

variable {n : Type} [Fintype n] [DecidableEq n]

local notation "Mat" => Matrix n n ℂ

def leakage (E p : Mat) : ℝ := traceR (E * p) - traceR ((E * p * E) * (E * p * E))

omit [DecidableEq n] in
theorem trace_sandwich (E p : Mat) (hE₂ : E * E = E) :
    Matrix.trace (E * p * E) = Matrix.trace (E * p) := by
  rw [Matrix.trace_mul_cycle, hE₂]

omit [DecidableEq n] in
theorem trace_sandwich_sq (E p : Mat) (hE₂ : E * E = E) :
    Matrix.trace ((E * p * E) * (E * p * E)) = Matrix.trace (E * (p * E * p)) := by
  have h : (E * p * E) * (E * p * E) = (E * p * E * p) * E := by
    calc
      _ = E * p * (E * E) * p * E := by noncomm_ring
      _ = _ := by rw [hE₂]
  rw [h, Matrix.trace_mul_comm (E * p * E * p) E]
  congr 1
  calc
    _ = (E * E) * (p * E * p) := by noncomm_ring
    _ = _ := by rw [hE₂]

omit [DecidableEq n] in
theorem trace_drift (E p : Mat) (hE₂ : E * E = E) (t : ℝ) :
    traceR (E * (t • (E * p + p * E - (2 : ℝ) • (p * E * p)))) = 2 * t * leakage E p := by
  rw [mul_smul_comm, Matrix.mul_sub, Matrix.mul_add, mul_smul_comm, ← Matrix.mul_assoc E E p, hE₂]
  simp only [traceR, leakage, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sub,
    Complex.smul_re, Complex.add_re, Complex.sub_re, ← trace_sandwich_sq E p hE₂]
  rw [← Matrix.mul_assoc E p E, trace_sandwich E p hE₂]
  change t * ((E * p).trace.re + (E * p).trace.re - 2 * _) = _
  ring

theorem stretch_trace_hasDerivAt (P E Y : Mat) (hE : Eᴴ = E) (hE₂ : E * E = E) (t x : ℝ)
    (hG : IsUnit (gram P (stretch t E Y x))) :
    HasDerivAt (fun y => traceR (E * rangeProjection P (stretch t E Y y)))
      (2 * t * leakage E (rangeProjection P (stretch t E Y x))) x := by
  have hD := rangeProjection_hasDerivAt P E hE t x _ (stretch_hasDerivAt t E Y hE₂ x) hG
  have h := traceRe.hasFDerivAt.comp_hasDerivAt x (hD.const_mul E)
  change HasDerivAt _ (traceR (E * (t • (_ + _ - (2 : ℝ) • _)))) x at h
  exact (trace_drift E _ hE₂ t) ▸ h

theorem leakage_gram (E p : Mat) (hE : Eᴴ = E) (hE₂ : E * E = E)
    (hp : pᴴ = p) (hp₂ : p * p = p) :
    leakage E p = traceR (((1 - E) * p * E)ᴴ * ((1 - E) * p * E)) := by
  have he : (1 - E) * (1 - E) = 1 - E := by
    calc
      _ = 1 - E - E + E * E := by noncomm_ring
      _ = _ := by rw [hE₂]; abel
  have hA : (((1 - E) * p * E)ᴴ * ((1 - E) * p * E)) =
      E * p * E - E * p * E * p * E := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hE, hp]
    calc
      _ = E * p * ((1 - E) * (1 - E)) * p * E := by noncomm_ring
      _ = E * (p * p) * E - E * p * E * p * E := by rw [he]; noncomm_ring
      _ = _ := by rw [hp₂]
  rw [hA]
  unfold leakage traceR
  rw [Matrix.trace_sub, Complex.sub_re, trace_sandwich E p hE₂]
  congr 1
  have hProd : E * p * E * p * E = (E * p * E) * (E * p * E) := calc
    _ = E * p * (E * E) * p * E := by rw [hE₂]
    _ = _ := by noncomm_ring
  rw [hProd]

omit [DecidableEq n] in
theorem leakage_nonneg (E p : Mat) (hE : Eᴴ = E) (hE₂ : E * E = E)
    (hp : pᴴ = p) (hp₂ : p * p = p) : 0 ≤ leakage E p := by
  classical
  rw [leakage_gram E p hE hE₂ hp hp₂]
  exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg).1

omit [Fintype n] [DecidableEq n] in
theorem uniform_stretch_identity (f m : ℝ → ℝ) (t : ℝ)
    (hf : ContinuousOn f (Set.Icc (-1) 1))
    (hd : ∀ x ∈ Set.Ioo (-1) 1, HasDerivAt f (2 * t * m x) x)
    (hm : ContinuousOn m (Set.Icc (-1) 1)) :
    (∫ x in (-1 : ℝ)..1, x * f x) = t * ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * m x := by
  have hI : Set.uIcc (-1 : ℝ) 1 = Set.Icc (-1) 1 := Set.uIcc_of_le (by norm_num)
  have hD (x : ℝ) : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-(2 * x)) x := by
    have h : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa [Pi.pow_apply] using ((hasDerivAt_id x).fun_pow 2)
    exact h.const_sub 1
  have hC : ContinuousOn (fun x : ℝ => 2 * t * m x) (Set.uIcc (-1) 1) := by
    rw [hI]
    exact continuousOn_const.mul hm
  have h := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a := (-1 : ℝ)) (b := 1)
    (u := fun x => 1 - x ^ 2) (u' := fun x => -(2 * x)) (v := f) (v' := fun x => 2 * t * m x)
    (by fun_prop) (by simpa only [hI] using hf) (fun x _ => hD x)
    (by simpa only [min_eq_left (by norm_num : (-1 : ℝ) ≤ 1),
      max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)] using hd)
    (Continuous.intervalIntegrable (by fun_prop) _ _) hC.intervalIntegrable
  norm_num at h
  have hleft (x : ℝ) : (1 - x ^ 2) * (2 * t * m x) = (2 * t) * ((1 - x ^ 2) * m x) := by ring
  have hright (x : ℝ) : 2 * x * f x = (2 : ℝ) * (x * f x) := by ring
  simp only [hleft, hright, intervalIntegral.integral_const_mul] at h
  linarith

end Papers.LowTotalDegree.BCSHalting.ALTStretchTrace
