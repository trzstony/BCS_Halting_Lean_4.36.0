module

public import Papers.LowTotalDegree.BCSHalting.TracialSignIndicators
public import Papers.LowTotalDegree.BCSHalting.SignMajorityAngle
import Mathlib.Tactic

/-! The weak-mean mass estimate on actual tracial-limit events. The
lower bound uses positivity of an intersection of commuting events;
the upper bound uses the common conditional mean and the operator angle. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialMajorityWeakMass

open Filter TracialHilbertAction TracialLimitFunctional TracialSignIndicators
open SignCovarianceBounds SignMajorityAngle
open scoped InnerProductSpace

variable {ι : Type} (dim : ι → ℕ) (Ω : Ultrafilter ι)

theorem event_mul {e f : E dim Ω} (he : IsEvent dim Ω e) (hf : IsEvent dim Ω f)
    (hComm : Commute e f) : IsEvent dim Ω (e * f) := by
  constructor
  · rw [star_mul, he.1, hf.1, hComm.eq]
  · calc
      (e * f) * (e * f) = e * (f * e) * f := by noncomm_ring
      _ = (e * e) * (f * f) := by rw [← hComm.eq]; noncomm_ring
      _ = e * f := by rw [he.2, hf.2]

theorem mass_add (a b : E dim Ω) :
    mass dim Ω (a + b) = mass dim Ω a + mass dim Ω b := by
  unfold mass
  rw [trace_add, Complex.add_re]

theorem mass_sub (a b : E dim Ω) :
    mass dim Ω (a - b) = mass dim Ω a - mass dim Ω b := by
  unfold mass
  have h : traceFun dim Ω (a - b) = traceFun dim Ω a - traceFun dim Ω b :=
    (TracialHilbertCore.traceLinear dim Ω).map_sub a b
  rw [h, Complex.sub_re]

theorem event_complement {e : E dim Ω} (he : IsEvent dim Ω e) :
    IsEvent dim Ω (1 - e) := by
  constructor
  · rw [star_sub, star_one, he.1]
  · rw [sub_mul, one_mul, mul_sub, mul_one, he.2, sub_self, sub_zero]

theorem event_mass_le_one (hd : ∀ᶠ i in (Ω : Filter ι), 0 < dim i)
    {e : E dim Ω} (he : IsEvent dim Ω e) : mass dim Ω e ≤ 1 := by
  have h := mass_nonneg dim Ω (event_complement dim Ω he)
  rw [mass_sub, show mass dim Ω (1 : E dim Ω) = 1 by
    unfold mass
    rw [trace_one dim Ω hd]
    rfl] at h
  linarith

theorem intersection_le_of_covariance {t ε j θ : ℝ}
    (ht : 0 ≤ t) (hθ : 0 ≤ θ)
    (hCov : |j - t * ε| ≤ θ * Real.sqrt (t * (1 - t)) * Real.sqrt (ε * (1 - ε))) :
    j ≤ t * ε + θ * Real.sqrt (t * ε) := by
  have hVarT : t * (1 - t) ≤ t := by nlinarith only [sq_nonneg t]
  have hVarE : ε * (1 - ε) ≤ ε := by nlinarith only [sq_nonneg ε]
  have h := (le_abs_self _).trans hCov
  have hSqrt : Real.sqrt (t * (1 - t)) * Real.sqrt (ε * (1 - ε)) ≤ Real.sqrt (t * ε) := by
    rw [Real.sqrt_mul ht ε]
    exact mul_le_mul (Real.sqrt_le_sqrt hVarT) (Real.sqrt_le_sqrt hVarE)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h' := mul_le_mul_of_nonneg_left hSqrt hθ
  rw [← mul_assoc] at h'
  linarith

set_option maxHeartbeats 800000 in
-- The algebra structure of tracial quotients is expensive to unfold.
/-- The lower correlation bound counts the two failing pair equations
by the union bound, with their overlap retaining its nonnegative mass. -/
theorem masked_product_lower {B e f a b : E dim Ω}
    (hB : IsEvent dim Ω B) (he : IsEvent dim Ω e) (hf : IsEvent dim Ω f)
    (hBe : Commute B e) (hBf : Commute B f) (hef : Commute e f)
    (hProd : a * b = (1 - (e + e)) * (1 - (f + f))) :
    mass dim Ω B - 2 * joint dim Ω B e - 2 * joint dim Ω B f ≤ mass dim Ω (B * (a * b)) := by
  have hPos : 0 ≤ mass dim Ω ((B * e) * f) := mass_nonneg dim Ω
    (event_mul dim Ω (event_mul dim Ω hB he hBe) hf (hBf.mul_left hef))
  have hExp : B * ((1 - (e + e)) * (1 - (f + f))) =
      B - (B * e + B * e) - (B * f + B * f) +
        (((B * e) * f + (B * e) * f) + ((B * e) * f + (B * e) * f)) := by
    noncomm_ring
  rw [hProd, hExp]
  unfold joint
  simp only [mass_sub, mass_add]
  linarith

set_option maxHeartbeats 900000 in
-- Resolve the trace inner product and quotient involution.
theorem masked_sign_norm_sq {B a : E dim Ω}
    (hB : IsEvent dim Ω B) (ha : star a = a) (ha2 : a * a = 1) :
    ‖coeL2 dim Ω (B * a)‖ ^ 2 = mass dim Ω B := by
  rw [← @inner_self_eq_norm_sq ℂ, inner_lift, star_mul, hB.1, ha,
    ← mul_assoc (a * B) B a, mul_assoc a B B, hB.2, trace_mul_comm dim Ω (a * B) a,
    ← mul_assoc, ha2, one_mul]
  rfl

set_option maxHeartbeats 900000 in
-- Resolve the trace inner product and quotient involution.
theorem masked_sign_inner_re {B a b : E dim Ω}
    (hB : IsEvent dim Ω B) (ha : star a = a) (hab : Commute a b) :
    (⟪coeL2 dim Ω (B * a), coeL2 dim Ω (B * b)⟫_ℂ).re =
      mass dim Ω (B * (a * b)) := by
  rw [inner_lift, star_mul, hB.1, ha, ← mul_assoc (a * B) B b, mul_assoc a B B, hB.2,
    mul_assoc, trace_mul_comm dim Ω a (B * b), mul_assoc B b a, ← hab.eq]
  rfl

set_option maxHeartbeats 1000000 in
-- Apply the long projection inequality in the concrete completed representation.
/-- The actual tracial weak-set bound, given its common projected
prediction, and the covariance estimates with the two failing events. -/
theorem weak_mass_tracial
    (P Q D : Submodule ℂ (L2 dim Ω))
    [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection] [D.HasOrthogonalProjection]
    (hDP : D ≤ P) (hDQ : D ≤ Q)
    (hAngle : ‖P.starProjection.comp Q.starProjection - D.starProjection‖ ≤ 1 / 10000)
    {B e f a b : E dim Ω}
    (hB : IsEvent dim Ω B) (he : IsEvent dim Ω e) (hf : IsEvent dim Ω f)
    (hBe : Commute B e) (hBf : Commute B f) (hef : Commute e f)
    (ha : star a = a) (ha2 : a * a = 1) (hb : star b = b) (hb2 : b * b = 1)
    (hab : Commute a b) (hProd : a * b = (1 - (e + e)) * (1 - (f + f)))
    (hx : coeL2 dim Ω (B * a) ∈ P) (hy : coeL2 dim Ω (B * b) ∈ Q)
    {m : L2 dim Ω}
    (hmx : D.starProjection (coeL2 dim Ω (B * a)) = m)
    (hmy : D.starProjection (coeL2 dim Ω (B * b)) = m)
    (hm : ‖m‖ ^ 2 ≤ (81 / 100 : ℝ) * mass dim Ω B)
    {ε : ℝ} (hε : 0 ≤ ε) (hεsmall : ε ≤ 1 / 100)
    (hIntE : joint dim Ω B e ≤ mass dim Ω B * ε +
      (1 / 10000) * Real.sqrt (mass dim Ω B * ε))
    (hIntF : joint dim Ω B f ≤ mass dim Ω B * ε +
      (1 / 10000) * Real.sqrt (mass dim Ω B * ε)) :
    mass dim Ω B ≤ 800 * (1 / 10000 : ℝ) ^ 2 * ε := by
  have hLow := masked_product_lower dim Ω hB he hf hBe hBf hef hProd
  have hHigh := common_projection_correlation_le P Q D hDP hDQ hAngle hx hy
    (masked_sign_norm_sq dim Ω hB ha ha2) (masked_sign_norm_sq dim Ω hB hb hb2) hmx hmy hm
  change (⟪coeL2 dim Ω (B * a), coeL2 dim Ω (B * b)⟫_ℂ).re ≤ _ at hHigh
  rw [masked_sign_inner_re dim Ω hB ha hab] at hHigh
  exact weak_mass_le (mass_nonneg dim Ω hB) hε hεsmall (by linarith)

end Papers.LowTotalDegree.BCSHalting.TracialMajorityWeakMass
