module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic

/-! A cleaned spectrum gives a uniform operator estimate on a rectangle. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTSpectralLineApproximation

open scoped InnerProductSpace

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem inner_apply (b : OrthonormalBasis ι ℂ E) (F : E →ₗ[ℂ] E)
    (lam : ι → ℂ) (hF : ∀ i, F (b i) = lam i • b i) (X : E) (i : ι) :
    ⟪b i, F X⟫_ℂ = lam i * ⟪b i, X⟫_ℂ := by
  classical
  have hb := (orthonormal_iff_ite.mp b.orthonormal)
  have he := congrArg F (b.sum_repr' X).symm
  simp only [map_sum, map_smul, hF] at he
  rw [he]
  simp only [inner_sum, inner_smul_right, hb, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact mul_comm _ _

theorem bound_of_inner (b : OrthonormalBasis ι ℂ E) (X Y : E) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (h : ∀ i, ‖⟪b i, Y⟫_ℂ‖ ≤ ρ * ‖⟪b i, X⟫_ℂ‖) :
    ‖Y‖ ≤ ρ * ‖X‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hρ (norm_nonneg _))).mp
  rw [← b.sum_sq_norm_inner_right Y, mul_pow, ← b.sum_sq_norm_inner_right X, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hρ (norm_nonneg _))).mpr (h i)

theorem bound_small (b : OrthonormalBasis ι ℂ E) (F : E →ₗ[ℂ] E)
    (lam : ι → ℂ) (hF : ∀ i, F (b i) = lam i • b i) (X : E) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hlam : ∀ i, ‖lam i‖ ≤ ρ) : ‖F X‖ ≤ ρ * ‖X‖ := by
  apply bound_of_inner b X (F X) ρ hρ
  intro i
  rw [inner_apply b F lam hF, norm_mul]
  exact mul_le_mul_of_nonneg_right (hlam i) (norm_nonneg _)

theorem bound_one_line (b : OrthonormalBasis ι ℂ E) (F : E →ₗ[ℂ] E)
    (lam : ι → ℂ) (hF : ∀ i, F (b i) = lam i • b i) (X : E) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (j : ι) (hlam : ‖lam j - 1‖ ≤ ρ) (hLow : ∀ i, i ≠ j → ‖lam i‖ ≤ ρ) :
    ‖F X - ⟪b j, X⟫_ℂ • b j‖ ≤ ρ * ‖X‖ := by
  classical
  apply bound_of_inner b X _ ρ hρ
  intro i
  rw [inner_sub_right, inner_apply b F lam hF, inner_smul_right,
    (orthonormal_iff_ite.mp b.orthonormal)]
  by_cases h : i = j
  · subst i
    rw [ite_eq_left rfl, mul_one, show lam j * ⟪b j, X⟫_ℂ - ⟪b j, X⟫_ℂ =
      (lam j - 1) * ⟪b j, X⟫_ℂ by ring, norm_mul]
    exact mul_le_mul_of_nonneg_right hlam (norm_nonneg _)
  · rw [ite_eq_right h, mul_zero, sub_zero, norm_mul]
    exact mul_le_mul_of_nonneg_right (hLow i h) (norm_nonneg _)

theorem line_difference (u v X : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖⟪u, X⟫_ℂ • u - ⟪v, X⟫_ℂ • v‖ ≤ 2 * ‖u - v‖ * ‖X‖ := by
  have he : ⟪u, X⟫_ℂ • u - ⟪v, X⟫_ℂ • v =
      ⟪u, X⟫_ℂ • (u - v) + ⟪u - v, X⟫_ℂ • v := by
    rw [smul_sub, inner_sub_left, sub_smul]
    abel
  rw [he]
  calc
    _ ≤ ‖⟪u, X⟫_ℂ • (u - v)‖ + ‖⟪u - v, X⟫_ℂ • v‖ := norm_add_le _ _
    _ ≤ (‖u‖ * ‖X‖) * ‖u - v‖ + (‖u - v‖ * ‖X‖) * ‖v‖ := by
      simp only [norm_smul]
      gcongr <;> exact norm_inner_le_norm _ _
    _ = _ := by rw [hu, hv]; ring

theorem bound_replaced_line (b : OrthonormalBasis ι ℂ E) (F : E →ₗ[ℂ] E)
    (lam : ι → ℂ) (hF : ∀ i, F (b i) = lam i • b i) (X : E) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (j : ι) (hlam : ‖lam j - 1‖ ≤ ρ) (hLow : ∀ i, i ≠ j → ‖lam i‖ ≤ ρ)
    (v : E) (hv : ‖v‖ = 1) :
    ‖F X - ⟪v, X⟫_ℂ • v‖ ≤ (ρ + 2 * ‖b j - v‖) * ‖X‖ := by
  have he : F X - ⟪v, X⟫_ℂ • v =
      (F X - ⟪b j, X⟫_ℂ • b j) + (⟪b j, X⟫_ℂ • b j - ⟪v, X⟫_ℂ • v) := by abel
  rw [he, add_mul]
  exact (norm_add_le _ _).trans
    (add_le_add (bound_one_line b F lam hF X ρ hρ j hlam hLow)
      (line_difference (b j) v X (b.norm_eq_one j) hv))

def normalize (x : E) : E := ((‖x‖ : ℂ)⁻¹) • x

theorem normalize_unit (x : E) (hx : x ≠ 0) : ‖normalize x‖ = 1 := by
  simp only [normalize, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg x)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)

theorem normalize_difference (x y : E) (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖normalize x - normalize y‖ ≤ 2 * ‖x - y‖ / ‖x‖ := by
  have hx₀ : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hy₀ : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have he : normalize x - normalize y =
      ((‖x‖ : ℂ)⁻¹) • (x - y) +
        (((‖x‖⁻¹ - ‖y‖⁻¹ : ℝ) : ℂ)) • y := by
    simp only [normalize, Complex.ofReal_sub, Complex.ofReal_inv, sub_smul, smul_sub]
    abel
  have hs : ‖x‖⁻¹ - ‖y‖⁻¹ = (‖y‖ - ‖x‖) / (‖x‖ * ‖y‖) := by
    field_simp
  rw [he]
  calc
    _ ≤ ‖((‖x‖ : ℂ)⁻¹) • (x - y)‖ + ‖(((‖x‖⁻¹ - ‖y‖⁻¹ : ℝ) : ℂ)) • y‖ :=
      norm_add_le _ _
    _ = ‖x‖⁻¹ * ‖x - y‖ + |‖y‖ - ‖x‖| / ‖x‖ := by
      simp only [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg x), hs, abs_div, abs_of_pos (mul_pos hx₀ hy₀)]
      field_simp
    _ ≤ 2 * ‖x - y‖ / ‖x‖ := by
      have h : |‖y‖ - ‖x‖| ≤ ‖x - y‖ := by
        simpa only [norm_sub_rev y x] using abs_norm_sub_norm_le y x
      calc
        _ ≤ ‖x‖⁻¹ * ‖x - y‖ + ‖x - y‖ / ‖x‖ :=
          add_le_add_right (div_le_div_of_nonneg_right h hx₀.le) _
        _ = _ := by ring

end Papers.LowTotalDegree.BCSHalting.ALTSpectralLineApproximation
