module

public import Papers.LowTotalDegree.BCSHalting.TracialHilbertAction
public import Papers.LowTotalDegree.BCSHalting.SignCovarianceBounds
public import Papers.LowTotalDegree.BCSHalting.HilbertSubgroupProjection
import Mathlib.Tactic

/-! Events represented by self-adjoint projections in the actual bounded
tracial-limit algebra. The mass, conditional-on-constants covariance,
and negative event of a sign are their exact probability-algebra versions. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialSignIndicators

open Filter TracialHilbertAction TracialActionGeometry TracialLimitFunctional
open TracialHilbertCore SignCovarianceBounds
open scoped InnerProductSpace

variable {ι : Type} (dim : ι → ℕ) (Ω : Ultrafilter ι)

def IsEvent (e : E dim Ω) : Prop := star e = e ∧ e * e = e

def negative (a : E dim Ω) : E dim Ω := (1 / 2 : ℂ) • (1 - a)

def mass (e : E dim Ω) : ℝ := (traceFun dim Ω e).re

def joint (e f : E dim Ω) : ℝ := mass dim Ω (e * f)

theorem inner_lift (e f : E dim Ω) :
    ⟪coeL2 dim Ω e, coeL2 dim Ω f⟫_ℂ = traceFun dim Ω (star e * f) :=
  (UniformSpace.Completion.inner_coe e f).trans (TracialDenseAction.inner_eq_trace dim Ω e f)

set_option maxHeartbeats 1200000 in
-- Resolving the algebra, involution and scalars of the bounded quotient is expensive.
theorem negative_isEvent (a : E dim Ω) (ha : star a = a) (ha2 : a * a = 1) :
    IsEvent dim Ω (negative dim Ω a) := by
  constructor
  · unfold negative
    have hHalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by rw [star_div₀]; norm_num
    rw [star_smul_quotient dim Ω, star_sub, star_one, ha, hHalf]
  · unfold negative
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    have h : (1 - a) * (1 - a) = (2 : ℂ) • (1 - a) := by
      rw [show (2 : ℂ) • (1 - a) = (1 - a) + (1 - a) by rw [← two_smul ℂ]]
      rw [sub_mul, one_mul, mul_sub, mul_one, ha2]
      abel
    rw [h, smul_smul]
    norm_num

theorem mass_eq_norm_sq {e : E dim Ω} (he : IsEvent dim Ω e) :
    mass dim Ω e = ‖coeL2 dim Ω e‖ ^ 2 := by
  have h := @inner_self_eq_norm_sq ℂ _ _ _ _ (coeL2 dim Ω e)
  rw [inner_lift, he.1, he.2] at h
  exact h

theorem mass_nonneg {e : E dim Ω} (he : IsEvent dim Ω e) : 0 ≤ mass dim Ω e := by
  rw [mass_eq_norm_sq dim Ω he]
  positivity

theorem mass_pos {e : E dim Ω} (he : IsEvent dim Ω e) (hne : e ≠ 0) : 0 < mass dim Ω e := by
  refine lt_of_le_of_ne (mass_nonneg dim Ω he) ?_
  intro h
  exact hne (trace_faithful dim Ω e (by rw [he.1, he.2]; exact h.symm))

theorem inner_one (e : E dim Ω) :
    ⟪coeL2 dim Ω 1, coeL2 dim Ω e⟫_ℂ = traceFun dim Ω e := by
  rw [inner_lift, star_one, one_mul]

theorem unit_norm (hd : ∀ᶠ i in (Ω : Filter ι), 0 < dim i) : ‖coeL2 dim Ω 1‖ = 1 := by
  have h := @inner_self_eq_norm_sq ℂ _ _ _ _ (coeL2 dim Ω (1 : E dim Ω))
  rw [inner_one, trace_one dim Ω hd] at h
  change 1 = _ at h
  nlinarith [norm_nonneg (coeL2 dim Ω (1 : E dim Ω))]

theorem trace_eq_mass {e : E dim Ω} (he : IsEvent dim Ω e) :
    traceFun dim Ω e = (mass dim Ω e : ℂ) := by
  have h := @inner_self_eq_norm_sq_to_K ℂ _ _ _ _ (coeL2 dim Ω e)
  rw [inner_lift, he.1, he.2] at h
  rw [h, mass_eq_norm_sq dim Ω he]
  push_cast
  rfl

theorem variance_eq {e : E dim Ω} (he : IsEvent dim Ω e)
    (hd : ∀ᶠ i in (Ω : Filter ι), 0 < dim i) :
    ‖coeL2 dim Ω e - (mass dim Ω e : ℂ) • coeL2 dim Ω 1‖ ^ 2 =
      mass dim Ω e * (1 - mass dim Ω e) := by
  have hi : ⟪coeL2 dim Ω e, coeL2 dim Ω (1 : E dim Ω)⟫_ℂ =
      (mass dim Ω e : ℂ) := by
    rw [inner_lift, he.1, mul_one, trace_eq_mass dim Ω he]
  rw [@norm_sub_sq ℂ, ← mass_eq_norm_sq dim Ω he, inner_smul_right, hi,
    norm_smul, unit_norm dim Ω hd, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  change mass dim Ω e - 2 * ((mass dim Ω e : ℂ) * (mass dim Ω e : ℂ)).re +
    mass dim Ω e ^ 2 = _
  rw [← Complex.ofReal_mul, Complex.ofReal_re]
  ring

/-- The negative-event intersection has the expected Boolean identity
whenever the product is itself a sign. -/
theorem negative_joint (a b : E dim Ω)
    (hd : ∀ᶠ i in (Ω : Filter ι), 0 < dim i) :
    2 * joint dim Ω (negative dim Ω a) (negative dim Ω b) =
      mass dim Ω (negative dim Ω a) + mass dim Ω (negative dim Ω b) -
        mass dim Ω (negative dim Ω (a * b)) := by
  unfold joint mass negative
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, trace_smul]
  have hSub (x y : E dim Ω) :
      traceFun dim Ω (x - y) = traceFun dim Ω x - traceFun dim Ω y :=
    (traceLinear dim Ω).map_sub x y
  have hMul : (1 - a) * (1 - b) = 1 - b - (a - a * b) := by
    simp only [sub_mul, one_mul, mul_sub, mul_one]
    abel
  rw [hMul]
  simp only [hSub, trace_one dim Ω hd, Complex.mul_re, Complex.sub_re]
  norm_num
  ring

end Papers.LowTotalDegree.BCSHalting.TracialSignIndicators
