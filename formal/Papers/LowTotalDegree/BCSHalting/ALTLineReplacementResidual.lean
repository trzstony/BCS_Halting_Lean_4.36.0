module

public import Papers.LowTotalDegree.BCSHalting.ALTPhaseFreeLineReplacement
import Mathlib.Tactic

/-! Replace the unique high line by a composed unit direction using
only its residual and contractivity on the old line's complement. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTLineReplacementResidual

open InnerProductSpace ContinuousLinearMap ALTPhaseFreeLineReplacement
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
local notation "⟪" x ", " y "⟫" => inner ℂ x y

theorem line_residual_contracts (v x : H) (hv : ‖v‖ = 1) :
    ‖x - line v x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [line_pythagoras v x hv]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem line_commutes_of_symmetric_real_eigen (F : H →L[ℂ] H) (v : H) (lam : ℝ)
    (hEig : F v = (lam : ℂ) • v)
    (hSym : ∀ x y, ⟪x, F y⟫ = ⟪F x, y⟫) :
    ∀ x, line v (F x) = F (line v x) := by
  intro x
  have hStar : (starRingEnd ℂ) (lam : ℂ) = (lam : ℂ) := Complex.conj_ofReal _
  simp only [line, rankOne_apply, map_smul, hSym v x, hEig, inner_smul_left,
    hStar, smul_smul, mul_comm]

theorem line_replacement_from_residual (F : H →L[ℂ] H) (v w : H) (ρ : ℝ)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hρ : ρ < 1)
    (hComm : ∀ x, line v (F x) = F (line v x))
    (hLow : ∀ x, ⟪v, x⟫ = 0 → ‖F x‖ ≤ ρ * ‖x‖) :
    ‖line v - line w‖ ≤ ‖F w - w‖ / (1 - ρ) := by
  let e := w - line v w
  have hPos : 0 < 1 - ρ := sub_pos.mpr hρ
  have hOrth : ⟪v, e⟫ = 0 := line_residual_inner v w hv
  have hF : ‖F e‖ ≤ ρ * ‖e‖ := hLow _ hOrth
  have he : (F w - w) - line v (F w - w) = F e - e := by
    simp only [map_sub, hComm, e]
    abel
  have hComp : ‖F e - e‖ ≤ ‖F w - w‖ := by
    rw [← he]
    exact line_residual_contracts v _ hv
  have hTri : ‖e‖ ≤ ‖F e - e‖ + ‖F e‖ := by
    calc
      ‖e‖ = ‖(e - F e) + F e‖ := by rw [sub_add_cancel]
      _ ≤ ‖e - F e‖ + ‖F e‖ := norm_add_le _ _
      _ = _ := by rw [norm_sub_rev e (F e)]
  rw [line_difference_eq_residual v w hv hw]
  apply (le_div_iff₀ hPos).mpr
  change ‖e‖ * (1 - ρ) ≤ ‖F w - w‖
  linarith only [hF, hComp, hTri]

theorem approximate_operator_on_replaced_line (F : H →L[ℂ] H) (v w : H) (ρ : ℝ)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hρ : ρ < 1)
    (hComm : ∀ x, line v (F x) = F (line v x))
    (hLow : ∀ x, ⟪v, x⟫ = 0 → ‖F x‖ ≤ ρ * ‖x‖) :
    ‖F - line w‖ ≤ ‖F - line v‖ + ‖F w - w‖ / (1 - ρ) := by
  exact (norm_sub_le_norm_sub_add_norm_sub F (line v) (line w)).trans
    (add_le_add le_rfl (line_replacement_from_residual F v w ρ hv hw hρ hComm hLow))

end Papers.LowTotalDegree.BCSHalting.ALTLineReplacementResidual
