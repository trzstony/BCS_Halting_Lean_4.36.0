module

public import Papers.LowTotalDegree.BCSHalting.ALTLineReplacementResidual
import Mathlib.Tactic

/-! Norm estimate for an operator with a single high line and a low
orthogonal complement, and its phase-free replacement by a nearby
composed matrix unit. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTApproxHighLine

open InnerProductSpace ContinuousLinearMap ALTPhaseFreeLineReplacement ALTLineReplacementResidual
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
local notation "⟪" x ", " y "⟫" => inner ℂ x y

theorem operator_close_to_high_line (F : H →L[ℂ] H) (v : H) (lam ρ : ℝ)
    (hv : ‖v‖ = 1) (hρ : 0 ≤ ρ)
    (hNear : |lam - 1| ≤ ρ)
    (hEig : F v = (lam : ℂ) • v)
    (hSym : ∀ x y, ⟪x, F y⟫ = ⟪F x, y⟫)
    (hLow : ∀ x, ⟪v, x⟫ = 0 → ‖F x‖ ≤ ρ * ‖x‖) :
    ‖F - line v‖ ≤ ρ := by
  apply (F - line v).opNorm_le_bound hρ
  intro x
  let e := x - line v x
  let A := ((lam : ℂ) - 1) • line v x
  let B := F e
  have he : ⟪v, e⟫ = 0 := line_residual_inner v x hv
  have hEq : (F - line v) x = A + B := by
    have hAct : F (line v x) = (lam : ℂ) • line v x := by
      simp only [line, rankOne_apply, map_smul, hEig, smul_smul, mul_comm]
    have hSum : F x = F (line v x) + F e := by
      rw [← map_add, show line v x + e = x from add_sub_cancel _ _]
    change F x - line v x = A + B
    rw [hSum, hAct]
    simp only [A, B, sub_smul, one_smul]
    abel
  have hAB : ⟪A, B⟫ = 0 := by
    simp only [A, B, inner_smul_left, line, rankOne_apply, hSym v e, hEig, inner_smul_left,
      he, mul_zero]
  have hA : ‖A‖ ≤ ρ * ‖line v x‖ := by
    change ‖((lam : ℂ) - 1) • line v x‖ ≤ ρ * ‖line v x‖
    rw [norm_smul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hNear (norm_nonneg _)
  have hB : ‖B‖ ≤ ρ * ‖e‖ := hLow e he
  have hAS := pow_le_pow_left₀ (norm_nonneg _) hA 2
  have hBS := pow_le_pow_left₀ (norm_nonneg _) hB 2
  have hAB₂ : ‖A + B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
    simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hAB
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hρ (norm_nonneg _))).mp
  rw [hEq, hAB₂]
  simp only [mul_pow] at hAS hBS ⊢
  calc
    _ ≤ ρ ^ 2 * ‖line v x‖ ^ 2 + ρ ^ 2 * ‖e‖ ^ 2 := add_le_add hAS hBS
    _ = _ := by rw [← mul_add, ← line_pythagoras v x hv]

theorem high_line_replace_by_residual (F : H →L[ℂ] H) (v w : H) (lam ρ : ℝ)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hρ : 0 ≤ ρ) (hρ' : ρ < 1)
    (hNear : |lam - 1| ≤ ρ)
    (hEig : F v = (lam : ℂ) • v)
    (hSym : ∀ x y, ⟪x, F y⟫ = ⟪F x, y⟫)
    (hLow : ∀ x, ⟪v, x⟫ = 0 → ‖F x‖ ≤ ρ * ‖x‖) :
    ‖F - line w‖ ≤ ρ + ‖F w - w‖ / (1 - ρ) := by
  have hComm := line_commutes_of_symmetric_real_eigen F v lam hEig hSym
  exact (approximate_operator_on_replaced_line F v w ρ hv hw hρ' hComm hLow).trans
    (add_le_add (operator_close_to_high_line F v lam ρ hv hρ hNear hEig hSym hLow) le_rfl)

end Papers.LowTotalDegree.BCSHalting.ALTApproxHighLine
