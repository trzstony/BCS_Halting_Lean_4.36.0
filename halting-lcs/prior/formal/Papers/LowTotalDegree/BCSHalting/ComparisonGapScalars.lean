module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section
set_option linter.style.whitespace false
namespace Papers.LowTotalDegree.BCSHalting.ComparisonGapScalars

/-- The scalar certificate for the spectral inequality applied to the
Hermitian contraction in the revised comparison-row gap proof. -/
theorem spectral_certificate (z : ℝ) (hz : -1 ≤ z) (h'z : z ≤ 1) :
    (2*z^2-1)^2 ≤ (277 - 363*z + 150*(2*z^2-1))/64 := by
  have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr h'z) (sq_nonneg (z-3/8)))
    (show 0 ≤ z+7/4 by linarith)
  nlinarith only [h]

/-- The moment and orthogonal-projection estimates imply the exact
quadratic in the revised manuscript. -/
theorem comparison_quadratic (u d w τ : ℝ)
    (hd : 3*u^2-1 ≤ 2*d)
    (hw : 64*w ≤ 277-363*u+150*d)
    (hP : d ≤ τ + (5/6)*(1-u^2)+(3/10)*w) :
    2455*u^2 + 3267*u - 4378 ≤ 1920*τ := by
  calc
    2455*u^2 + 3267*u - 4378 ≤ 1600*u^2+3267*u+570*d-4093 := by linarith only [hd]
    _ ≤ 1920*τ := by linarith only [hw,hP]

theorem weighted_cauchy (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a*b) ≤ (5/6)*a + (3/10)*b := by
  have h := sq_nonneg ((5/6 : ℝ)*Real.sqrt a - (1/2)*Real.sqrt b)
  rw [Real.sqrt_mul ha]
  nlinarith only [h, Real.sq_sqrt ha, Real.sq_sqrt hb]

theorem first_comparison_bound (ζ u d τ : ℝ)
    (hu : u = 1-2*ζ) (hd : 3*u^2-1 ≤ 2*d)
    (hP : d ≤ τ + (1+Real.sqrt 3)*(1-u^2)) :
    1-τ ≤ (10+4*Real.sqrt 3)*ζ := by
  have h₁ : 1-τ ≤ (5/2+Real.sqrt 3)*(1-u^2) := by linarith only [hd,hP]
  have h₂ : 1-u^2 ≤ 4*ζ := by linarith only [hu, sq_nonneg (u-1)]
  calc
    1-τ ≤ (5/2+Real.sqrt 3)*(1-u^2) := h₁
    _ ≤ (5/2+Real.sqrt 3)*(4*ζ) :=
      mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = (10+4*Real.sqrt 3)*ζ := by ring

/-- With the revised comparison-row weight, even perfect local success
cannot raise the total success to 0.914 when the repeated-game value is
at most one millionth and the comparison quadratic holds. -/
theorem revised_gap (c l₀ l₁ τ : ℝ)
    (h₀ : l₀ ≤ 1) (h₁ : l₁ ≤ 1) (hτ : τ ≤ 1/1000)
    (hq : 2455*(2*c-1)^2 + 3267*(2*c-1) - 4378 ≤ 1920*τ) :
    (199/200)*c + (1/400)*l₀ + (1/400)*l₁ < 914/1000 := by
  have hc : c < 9135/10000 := by
    by_contra! hc
    have hp := mul_nonneg (show 0 ≤ c-9135/10000 by linarith)
      (show 0 ≤ (2*c-1)+827/1000 by linarith)
    nlinarith only [hp, hq, hτ, hc]
  linarith only [h₀,h₁,hc]

/-- The quadratic consequence with the unlinearized projection estimate. -/
theorem comparison_moment_bound (u d w τ : ℝ)
    (hu : u^2 ≤ 1) (hw₀ : 0 ≤ w)
    (hd : 3*u^2-1 ≤ 2*d) (hw : 64*w ≤ 277-363*u+150*d)
    (hP : d ≤ τ + Real.sqrt ((1-u^2)*w)) :
    2455*u^2 + 3267*u - 4378 ≤ 1920*τ := by
  apply comparison_quadratic u d w τ hd hw
  have h := weighted_cauchy (1-u^2) w (by linarith) hw₀
  linarith only [hP,h]

/-- Old local-test weights are exactly fifty times the revised weights.
The increase in the comparison weight can only help this estimate. -/
theorem projective_recovery_reweight (c l₀ l₁ : ℝ) (hc : 0 ≤ c) :
    (3/4)*c + (1/8)*l₀ + (1/8)*l₁ ≤
      50*((199/200)*c + (1/400)*l₀ + (1/400)*l₁) := by
  linarith only [hc]

theorem projective_recovery_constant (B oldError newError decodedError : ℝ)
    (hB : 0 ≤ B) (hdec : decodedError ≤ 1040*B*oldError)
    (hw : oldError ≤ 50*newError) :
    decodedError ≤ 52000*B*newError := by
  calc
    decodedError ≤ 1040*B*oldError := hdec
    _ ≤ 1040*B*(50*newError) := mul_le_mul_of_nonneg_left hw (by positivity)
    _ = 52000*B*newError := by ring

end Papers.LowTotalDegree.BCSHalting.ComparisonGapScalars
