module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! The projection and scalar inequalities used for codeword separation
and the exceptional sets in one invariant-sign correction. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.SignCovarianceBounds

open scoped InnerProductSpace

section Projection

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable (P Q D : Submodule 𝕜 H)
variable [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection] [D.HasOrthogonalProjection]

/-- The norm angle controls projection onto one fixed space for a vector
fixed by the other. -/
theorem projection_difference_le {θ : ℝ}
    (hAngle : ‖P.starProjection.comp Q.starProjection - D.starProjection‖ ≤ θ)
    {y : H} (hy : y ∈ Q) :
    ‖P.starProjection y - D.starProjection y‖ ≤ θ * ‖y‖ := by
  have h : (P.starProjection.comp Q.starProjection - D.starProjection) y =
      P.starProjection y - D.starProjection y := by
    simp [Q.starProjection_eq_self_iff.mpr hy]
  rw [← h]
  exact ((P.starProjection.comp Q.starProjection - D.starProjection).le_opNorm y).trans
    (mul_le_mul_of_nonneg_right hAngle (norm_nonneg y))

/-- Covariance conditional on the common fixed space, with both conditional
means subtracted. -/
theorem centered_covariance_le
    (hDP : D ≤ P) (hDQ : D ≤ Q) {θ : ℝ}
    (hAngle : ‖P.starProjection.comp Q.starProjection - D.starProjection‖ ≤ θ)
    {x y : H} (hx : x ∈ P) (hy : y ∈ Q) :
    ‖⟪x, y⟫_𝕜 - ⟪D.starProjection x, D.starProjection y⟫_𝕜‖ ≤
      θ * ‖x - D.starProjection x‖ * ‖y - D.starProjection y‖ := by
  let x₀ := x - D.starProjection x
  let y₀ := y - D.starProjection y
  have hxD : D.starProjection x ∈ D := (D.orthogonalProjectionOnto x).property
  have hyD : D.starProjection y ∈ D := (D.orthogonalProjectionOnto y).property
  have hx₀ : x₀ ∈ P := P.sub_mem hx (hDP hxD)
  have hy₀ : y₀ ∈ Q := Q.sub_mem hy (hDQ hyD)
  have hy₀D : D.starProjection y₀ = 0 := by
    change D.starProjection (y - D.starProjection y) = 0
    rw [map_sub, D.starProjection_eq_self_iff.mpr hyD, sub_self]
  have hid : ⟪x, y⟫_𝕜 - ⟪D.starProjection x, D.starProjection y⟫_𝕜 =
      ⟪x₀, y₀⟫_𝕜 := by
    have h₁ : ⟪x, D.starProjection y⟫_𝕜 =
        ⟪D.starProjection x, D.starProjection y⟫_𝕜 := by
      rw [D.inner_starProjection_left_eq_right,
        D.starProjection_eq_self_iff.mpr hyD]
    have h₂ : ⟪D.starProjection x, y⟫_𝕜 =
        ⟪D.starProjection x, D.starProjection y⟫_𝕜 := by
      rw [D.inner_starProjection_left_eq_right, h₁]
    simp only [x₀, y₀, inner_sub_left, inner_sub_right, h₁, h₂]
    ring
  have hproj : ⟪x₀, y₀⟫_𝕜 = ⟪x₀, P.starProjection y₀⟫_𝕜 := by
    rw [← P.inner_starProjection_left_eq_right, P.starProjection_eq_self_iff.mpr hx₀]
  have hMove := projection_difference_le P Q D hAngle hy₀
  rw [hy₀D, sub_zero] at hMove
  rw [hid, hproj]
  calc
    _ ≤ ‖x₀‖ * ‖P.starProjection y₀‖ := norm_inner_le_norm _ _
    _ ≤ ‖x₀‖ * (θ * ‖y₀‖) := mul_le_mul_of_nonneg_left hMove (norm_nonneg _)
    _ = _ := by ring

end Projection

/-- Separation of any nontrivial codeword once its two line indicators
have covariance at most θ times their common variance. -/
theorem separation_of_covariance {p θ : ℝ} (hp : 0 < p)
    (hθ : 0 ≤ θ) (hCov : |p / 2 - p ^ 2| ≤ θ * (p * (1 - p))) :
    |p - 1 / 2| ≤ θ := by
  have hId : |p / 2 - p ^ 2| = p * |p - 1 / 2| := by
    rw [show p / 2 - p ^ 2 = -(p * (p - 1 / 2)) by ring, abs_neg, abs_mul, abs_of_pos hp]
  rw [hId] at hCov
  have hBound : |p - 1 / 2| ≤ θ * (1 - p) := by
    apply le_of_mul_le_mul_left _ hp
    calc
      p * |p - 1 / 2| ≤ θ * (p * (1 - p)) := hCov
      _ = p * (θ * (1 - p)) := by ring
  exact hBound.trans (by nlinarith [mul_nonneg hθ hp.le])

/-- Exact weak-conditional-mean mass bound in §7. The case of zero mass
does not divide by either probability. -/
theorem weak_mass_le {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 ≤ ε) (hεsmall : ε ≤ 1 / 100)
    (hComp : t - 4 * (t * ε + (1 / 10000) * Real.sqrt (t * ε)) ≤
      (81 / 100 + 1 / 10000) * t) :
    t ≤ 800 * (1 / 10000 : ℝ) ^ 2 * ε := by
  have hProd : 0 ≤ t * ε := mul_nonneg ht hε
  have hSqrt : 0 ≤ Real.sqrt (t * ε) := Real.sqrt_nonneg _
  have hSqrtSq : Real.sqrt (t * ε) ^ 2 = t * ε := Real.sq_sqrt hProd
  have hEt : 0 ≤ t * (1 / 100 - ε) := mul_nonneg ht (sub_nonneg.mpr hεsmall)
  have h : (1499 / 10000 : ℝ) * t ≤ (4 / 10000 : ℝ) * Real.sqrt (t * ε) := by
    linarith
  have hSq : ((1499 / 10000 : ℝ) * t) ^ 2 ≤
      ((4 / 10000 : ℝ) * Real.sqrt (t * ε)) ^ 2 := by
    exact (sq_le_sq₀ (show (0 : ℝ) ≤ (1499 / 10000 : ℝ) * t by positivity)
      (mul_nonneg (by norm_num) hSqrt)).2 h
  by_cases ht0 : t = 0
  · subst t
    positivity
  · have htPos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    have hScaled : t * t ≤ t * (800 * (1 / 10000 : ℝ) ^ 2 * ε) := by
      nlinarith [hSq, hSqrtSq, hProd]
    exact le_of_mul_le_mul_left hScaled htPos

/-- The three independent exceptional sets have the exact budget used
by the geometric correction iteration. -/
theorem exceptional_union_budget {ε t e₁ e₂ e₃ : ℝ}
    (ht : t ≤ 800 * (1 / 10000 : ℝ) ^ 2 * ε)
    (h₁ : e₁ ≤ t + 400 * (1 / 10000 : ℝ) ^ 2 * ε)
    (h₂ : e₂ ≤ t + 400 * (1 / 10000 : ℝ) ^ 2 * ε)
    (h₃ : e₃ ≤ t + 400 * (1 / 10000 : ℝ) ^ 2 * ε) :
    e₁ + e₂ + e₃ ≤ 3600 * (1 / 10000 : ℝ) ^ 2 * ε := by
  linarith

end Papers.LowTotalDegree.BCSHalting.SignCovarianceBounds
