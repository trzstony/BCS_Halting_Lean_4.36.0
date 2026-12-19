module

public import Papers.LowTotalDegree.BCSHalting.SignCovarianceBounds
import Mathlib.Tactic

/-! The common-projection upper bound and the Chebyshev/union constants
in §7, Step 3. The weak set is handled without assuming independence of
the two predictions. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.SignMajorityAngle

open SignCovarianceBounds
open scoped InnerProductSpace

section Inner

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable (P Q D : Submodule 𝕜 H)
variable [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection] [D.HasOrthogonalProjection]

theorem residual_norm_le (x : H) : ‖x - D.starProjection x‖ ≤ ‖x‖ := by
  calc
    ‖x - D.starProjection x‖ = ‖Dᗮ.starProjection x‖ := by
      rw [Submodule.starProjection_orthogonal]
      rfl
    _ ≤ ‖Dᗮ.starProjection‖ * ‖x‖ := Dᗮ.starProjection.le_opNorm x
    _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right Dᗮ.starProjection_norm_le (norm_nonneg _)
    _ = _ := one_mul _

/-- The two conditioned predictions need not be independent. A common
orthogonal projection controls their correlation through the exact angle. -/
theorem common_projection_correlation_le {θ t : ℝ}
    (hDP : D ≤ P) (hDQ : D ≤ Q)
    (hAngle : ‖P.starProjection.comp Q.starProjection - D.starProjection‖ ≤ θ)
    {x y m : H} (hx : x ∈ P) (hy : y ∈ Q)
    (hxNorm : ‖x‖ ^ 2 = t) (hyNorm : ‖y‖ ^ 2 = t)
    (hMx : D.starProjection x = m) (hMy : D.starProjection y = m)
    (hm : ‖m‖ ^ 2 ≤ (81 / 100 : ℝ) * t) :
    RCLike.re ⟪x, y⟫_𝕜 ≤ (81 / 100 + θ) * t := by
  have hθ : 0 ≤ θ := (norm_nonneg _).trans hAngle
  have hxy : ‖x‖ = ‖y‖ := by
    have hEq : ‖x‖ ^ 2 = ‖y‖ ^ 2 := hxNorm.trans hyNorm.symm
    nlinarith [norm_nonneg x, norm_nonneg y]
  have hProd : ‖x‖ * ‖y‖ = t := by rw [← hxy, ← pow_two, hxNorm]
  have h := centered_covariance_le P Q D hDP hDQ hAngle hx hy
  have hRes : ‖x - D.starProjection x‖ * ‖y - D.starProjection y‖ ≤ ‖x‖ * ‖y‖ :=
    mul_le_mul (residual_norm_le D x) (residual_norm_le D y) (norm_nonneg _) (norm_nonneg _)
  have hAt : ‖⟪x, y⟫_𝕜 - ⟪D.starProjection x, D.starProjection y⟫_𝕜‖ ≤ θ * t := by
    refine h.trans ?_
    rw [mul_assoc, ← hProd]
    exact mul_le_mul_of_nonneg_left hRes hθ
  rw [hMx, hMy] at hAt
  have hReal := (RCLike.re_le_norm (⟪x, y⟫_𝕜 - ⟪m, m⟫_𝕜)).trans hAt
  rw [map_sub, inner_self_eq_norm_sq] at hReal
  nlinarith only [hReal, hm]

end Inner

/-- A difference of the conditional means of at least 0.1 costs at
least 0.01 in squared norm per point of its exceptional set. -/
theorem chebyshev_cost {a e ε : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε)
    (hCost : e / 100 ≤ a ^ 2) (hNorm : a ≤ 2 * (1 / 10000 : ℝ) * Real.sqrt ε) :
    e ≤ 400 * (1 / 10000 : ℝ) ^ 2 * ε := by
  have hSq := (sq_le_sq₀ ha (by positivity)).2 hNorm
  rw [mul_pow, Real.sq_sqrt hε] at hSq
  linarith

/-- Conditional disagreement at most 0.1 in each of three predictions
cannot conditionally support a wrong parity if the raw product is one. -/
theorem conditional_parity_of_budget {p₁ p₂ p₃ : ℝ} (bad : Bool)
    (h₁ : p₁ ≤ 1 / 10) (h₂ : p₂ ≤ 1 / 10) (h₃ : p₃ ≤ 1 / 10)
    (hUnion : bad = true → 1 ≤ p₁ + p₂ + p₃) : bad = false := by
  cases bad
  · rfl
  · have h := hUnion rfl
    linarith

end Papers.LowTotalDegree.BCSHalting.SignMajorityAngle
