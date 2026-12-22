module
public import Papers.LowTotalDegree.BCSHalting.CenterHeldAgreement
public import Papers.LowTotalDegree.BCSHalting.WeightedExpansionMasks
import Mathlib.Tactic

/-! Scalar variance on the restricted law is exactly squared
normalized distance to the scalar part of the actual matrix corner. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterBlockVariance
open Matrix Finset CenterSignRounding CenterMarkovBoundary WeightedCutHilbert
open WeightedAlmostErgodic HeldRestrictedKernel
open scoped BigOperators Matrix.Norms.Frobenius
variable {J n : Type} [Fintype J] [DecidableEq J] [Fintype n] [DecidableEq n]
variable (A : Atoms J n)
local notation "M" => Matrix n n ℂ

def restrictCoeff (B : J → Bool) (f : J → ℝ) (i : J) : ℝ :=
  if B i = true then f i else 0

def cornerMean (B : J → Bool) (f : J → ℝ) : ℝ :=
  ∑ i, restrMass (weight A) B i * f i

theorem trace_cut (B : J → Bool) :
    (cutProj A B).trace.re = cutMass (weight A) B := by
  rw [cutProj, trace_form]
  apply sum_congr rfl
  intro i _
  cases hi : B i <;> simp [indicator, hi]

theorem form_scale (a : ℝ) (f : J → ℝ) :
    (a : ℂ) • form A f = form A (fun i => a * f i) := by
  simp only [form, Finset.smul_sum, smul_smul, Complex.ofReal_mul]

theorem block_variance_eq (B : J → Bool) (f : J → ℝ) :
    ‖form A (restrictCoeff B f) - (cornerMean A B f : ℂ) • cutProj A B‖ ^ 2 /
      (cutProj A B).trace.re = variance (restrMass (weight A) B) f := by
  rw [trace_cut, cutProj, form_scale, form_sub, norm_sq_form, sum_div]
  unfold variance
  apply sum_congr rfl
  intro i _
  change weight A i * (restrictCoeff B f i - cornerMean A B f * indicator B i) ^ 2 /
      cutMass (weight A) B = restrMass (weight A) B i * (f i - cornerMean A B f) ^ 2
  cases hi : B i
  · simp [restrictCoeff, restrMass, indicator, hi]
  · simp only [restrictCoeff, restrMass, indicator, hi, ite_true, mul_one]
    ring

end Papers.LowTotalDegree.BCSHalting.CenterBlockVariance
