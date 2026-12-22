module

public import Papers.LowTotalDegree.BCSHalting.ALTLineReplacementResidual
public import Papers.LowTotalDegree.BCSHalting.ALTSpectralLineApproximation
import Mathlib.Tactic

/-! The uniform cleaned spectral estimate after phase-free replacement
of the sole high line by an arbitrary approximate fixed direction. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTSpectralResidualLine

open ALTPhaseFreeLineReplacement ALTLineReplacementResidual ALTSpectralLineApproximation
open InnerProductSpace
open scoped InnerProductSpace

variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [Fintype I]

theorem bound_line_by_residual (b : OrthonormalBasis I ℂ E) (F : E →ₗ[ℂ] E)
    (lam : I → ℂ) (hF : ∀ i, F (b i) = lam i • b i) (a : I)
    (ρ η : ℝ) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hHigh : ‖lam a - 1‖ ≤ ρ)
    (hLow : ∀ i, i ≠ a → ‖lam i‖ ≤ ρ)
    (v : E) (hv : ‖v‖ = 1) (hRes : ‖F v - v‖ ≤ η) (X : E) :
    ‖F X - ⟪v, X⟫_ℂ • v‖ ≤ (ρ + η / (1 - ρ)) * ‖X‖ := by
  let G := F.toContinuousLinearMap
  have hva : ‖b a‖ = 1 := b.norm_eq_one a
  have hComm (x : E) : line (b a) (G x) = G (line (b a) x) := by
    change ⟪b a, F x⟫_ℂ • b a = F (⟪b a, x⟫_ℂ • b a)
    have hCoeff := ALTSpectralLineApproximation.inner_apply b F lam hF x a
    rw [hCoeff, map_smul, hF a, smul_smul, mul_comm]
  have hOrth (x : E) (hx : ⟪b a, x⟫_ℂ = 0) : ‖G x‖ ≤ ρ * ‖x‖ := by
    change ‖F x‖ ≤ _
    apply bound_of_inner b x (F x) ρ hρ
    intro i
    rw [ALTSpectralLineApproximation.inner_apply b F lam hF x i, norm_mul]
    by_cases h : i = a
    · subst i
      simp only [hx, norm_zero, mul_zero, le_refl]
    · exact mul_le_mul_of_nonneg_right (hLow i h) (norm_nonneg _)
  have hBound : ‖G - line (b a)‖ ≤ ρ := by
    apply (G - line (b a)).opNorm_le_bound hρ
    intro x
    change ‖F x - ⟪b a, x⟫_ℂ • b a‖ ≤ ρ * ‖x‖
    exact bound_one_line b F lam hF x ρ hρ a hHigh hLow
  have h := approximate_operator_on_replaced_line G (b a) v ρ hva hv hρ' hComm hOrth
  have hG : ‖G - line v‖ ≤ ρ + η / (1 - ρ) := h.trans
    (add_le_add hBound (div_le_div_of_nonneg_right hRes (sub_pos.mpr hρ').le))
  have hX := (G - line v).le_opNorm X
  change ‖F X - ⟪v, X⟫_ℂ • v‖ ≤ _ at hX
  exact hX.trans (mul_le_mul_of_nonneg_right hG (norm_nonneg _))

end Papers.LowTotalDegree.BCSHalting.ALTSpectralResidualLine
