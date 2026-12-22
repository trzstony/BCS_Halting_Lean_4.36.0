module
public import Papers.LowTotalDegree.BCSHalting.SmoothingGapPowers
import Mathlib.Tactic

/-! The two residual estimates used after identifying the diagonal
smoothing sequence with the invariant projection. -/
@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.SmoothingResidual
open ContinuousLinearMap
open scoped InnerProductSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem projection_residual
    (T P : H →L[ℂ] H) (κ : ℝ) (hκ : 0 < κ)
    (hgap : ∀ x, κ * ‖x - P x‖ ^ 2 ≤ (1 - T).reApplyInnerSelf x) (x : H) :
    ‖x - P x‖ ≤ Real.sqrt ((1 - T).reApplyInnerSelf x / κ) :=
  Real.le_sqrt_of_sq_le ((le_div_iff₀ hκ).mpr (by simpa only [mul_comm] using hgap x))

theorem sqrt_energy_fixed (T P : H →L[ℂ] H) (hTP : T * P = P) (x : H) :
    Real.sqrt ((1 - T).reApplyInnerSelf (P x)) = 0 := by
  have hfix : T (P x) = P x := congrArg (fun X : H →L[ℂ] H => X x) hTP
  have hh : (1 - T).reApplyInnerSelf (P x) = 0 := by
    rw [reApplyInnerSelf_apply]
    change RCLike.re ⟪P x - T (P x), P x⟫_ℂ = 0
    simp [hfix]
  rw [hh, Real.sqrt_zero]

end Papers.LowTotalDegree.BCSHalting.SmoothingResidual
