module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic

/-! Upgrade the controlled correlations of fixed vectors perpendicular
to the common subspace to the operator-norm form of the angle bound. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ProjectionAngleFromCorrelation

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem normalized_inner_bound (V W D : Submodule ℝ H) (θ : ℝ)
    (hCorr : ∀ v ∈ V, v ∈ Dᗮ → ∀ w ∈ W, w ∈ Dᗮ →
      ‖v‖ ≤ 1 → ‖w‖ ≤ 1 → |⟪v, w⟫_ℝ| ≤ θ)
    (v : H) (hv : v ∈ V) (hvD : v ∈ Dᗮ) (w : H) (hw : w ∈ W) (hwD : w ∈ Dᗮ) :
    |⟪v, w⟫_ℝ| ≤ θ * ‖v‖ * ‖w‖ := by
  by_cases hv₀ : v = 0
  · simp [hv₀]
  by_cases hw₀ : w = 0
  · simp [hw₀]
  have hvN := norm_pos_iff.mpr hv₀
  have hwN := norm_pos_iff.mpr hw₀
  have hV : ‖‖v‖⁻¹ • v‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hvN.le),
      inv_mul_cancel₀ hvN.ne']
  have hW : ‖‖w‖⁻¹ • w‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hwN.le),
      inv_mul_cancel₀ hwN.ne']
  have hc := hCorr (‖v‖⁻¹ • v) (V.smul_mem _ hv) (Dᗮ.smul_mem _ hvD)
    (‖w‖⁻¹ • w) (W.smul_mem _ hw) (Dᗮ.smul_mem _ hwD) hV hW
  rw [real_inner_smul_left, real_inner_smul_right, abs_mul, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr hvN.le), abs_of_nonneg (inv_nonneg.mpr hwN.le)] at hc
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc hvN.le) hwN.le
  convert h using 1
  field_simp

/-- Exact pointwise operator angle; this is the manuscript's bound
before taking the supremum over unit inputs. -/
theorem projection_angle_apply (V W D : Submodule ℝ H)
    [V.HasOrthogonalProjection] [W.HasOrthogonalProjection] [D.HasOrthogonalProjection]
    (hDV : D ≤ V) (hDW : D ≤ W) (θ : ℝ) (hθ : 0 ≤ θ)
    (hCorr : ∀ v ∈ V, v ∈ Dᗮ → ∀ w ∈ W, w ∈ Dᗮ →
      ‖v‖ ≤ 1 → ‖w‖ ≤ 1 → |⟪v, w⟫_ℝ| ≤ θ)
    (x : H) : ‖V.starProjection (W.starProjection x) - D.starProjection x‖ ≤ θ * ‖x‖ := by
  let w := W.starProjection x - D.starProjection x
  let v := V.starProjection w
  have hxD : D.starProjection x ∈ D := (D.orthogonalProjectionOnto x).2
  have hw : w ∈ W := W.sub_mem (W.orthogonalProjectionOnto x).2 (hDW hxD)
  have hv : v ∈ V := (V.orthogonalProjectionOnto w).2
  have hwD : w ∈ Dᗮ := by
    apply (Submodule.mem_orthogonal _ _).2
    intro y hy
    change ⟪y, W.starProjection x - D.starProjection x⟫_ℝ = 0
    rw [inner_sub_right, ← W.inner_starProjection_left_eq_right,
      ← D.inner_starProjection_left_eq_right,
      W.starProjection_eq_self_iff.mpr (hDW hy), D.starProjection_eq_self_iff.mpr hy, sub_self]
  have hvD : v ∈ Dᗮ := by
    apply (Submodule.mem_orthogonal _ _).2
    intro y hy
    change ⟪y, V.starProjection w⟫_ℝ = 0
    rw [← V.inner_starProjection_left_eq_right, V.starProjection_eq_self_iff.mpr (hDV hy)]
    exact (Submodule.mem_orthogonal _ _).1 hwD y hy
  have hWNorm : ‖w‖ ≤ ‖x‖ := by
    have he : w = W.starProjection (x - D.starProjection x) := by
      rw [map_sub, W.starProjection_eq_self_iff.mpr (hDW hxD)]
    rw [he]
    refine (W.norm_starProjection_apply_le _).trans ?_
    rw [← D.starProjection_orthogonal_val]
    exact Dᗮ.norm_starProjection_apply_le x
  have hInner : ⟪v, w⟫_ℝ = ‖v‖ ^ 2 := by
    have he := V.inner_starProjection_left_eq_right v w
    rw [V.starProjection_eq_self_iff.mpr hv] at he
    exact he.trans (real_inner_self_eq_norm_sq _)
  have hBound := normalized_inner_bound V W D θ hCorr v hv hvD w hw hwD
  rw [hInner, abs_of_nonneg (sq_nonneg _)] at hBound
  have hVNorm : ‖v‖ ≤ θ * ‖w‖ := by
    by_cases hv₀ : v = 0
    · simp [hv₀, mul_nonneg hθ (norm_nonneg w)]
    · have hp := norm_pos_iff.mpr hv₀
      rw [pow_two, mul_right_comm θ] at hBound
      exact le_of_mul_le_mul_right hBound hp
  have he : v = V.starProjection (W.starProjection x) - D.starProjection x := by
    change V.starProjection (W.starProjection x - D.starProjection x) = _
    rw [map_sub, V.starProjection_eq_self_iff.mpr (hDV hxD)]
  rw [← he]
  exact hVNorm.trans (mul_le_mul_of_nonneg_left hWNorm hθ)

/-- The operator statement of the fixed-space angle. -/
theorem projection_angle (V W D : Submodule ℝ H)
    [V.HasOrthogonalProjection] [W.HasOrthogonalProjection] [D.HasOrthogonalProjection]
    (hDV : D ≤ V) (hDW : D ≤ W) (θ : ℝ) (hθ : 0 ≤ θ)
    (hCorr : ∀ v ∈ V, v ∈ Dᗮ → ∀ w ∈ W, w ∈ Dᗮ →
      ‖v‖ ≤ 1 → ‖w‖ ≤ 1 → |⟪v, w⟫_ℝ| ≤ θ) :
    ‖V.starProjection.comp W.starProjection - D.starProjection‖ ≤ θ := by
  apply ContinuousLinearMap.opNorm_le_bound _ hθ
  exact projection_angle_apply V W D hDV hDW θ hθ hCorr

end Papers.LowTotalDegree.BCSHalting.ProjectionAngleFromCorrelation
