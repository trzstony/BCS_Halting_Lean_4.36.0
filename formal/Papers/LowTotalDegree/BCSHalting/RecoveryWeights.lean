module

public import Papers.LowTotalDegree.BCSHalting.RecoveryComparison
import Mathlib.Tactic

/-! The exact recovery constants after reweighting the three verifier branches. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.RecoveryWeights

noncomputable def oldLoss (δx δy δc : ℝ) : ℝ := δx / 8 + δy / 8 + 3 * δc / 4

noncomputable def newLoss (δx δy δc : ℝ) : ℝ := δx / 400 + δy / 400 + 199 * δc / 200

/-- Reweighting the local tests costs exactly the largest ratio, 50. -/
theorem old_le_new {δx δy δc : ℝ} (hc : 0 ≤ δc) :
    oldLoss δx δy δc ≤ 50 * newLoss δx δy δc := by
  unfold oldLoss newLoss
  linarith

theorem rejected_le_old {δx δy δc B : ℝ} (hy : 0 ≤ δy) (hc : 0 ≤ δc)
    (hB : 1 ≤ B) :
    10 * (13 * B * δx + 2 * B * δy + 9 * δc) ≤ 1040 * B * oldLoss δx δy δc := by
  unfold oldLoss
  have hB₀ : 0 ≤ B := by linarith
  nlinarith only [mul_nonneg hB₀ hy, mul_nonneg (sub_nonneg.mpr hB) hc, hc]

/-- The final comparison bound transfers to the reweighted verifier loss. -/
theorem rejected_le_new {δx δy δc B η err : ℝ} (hy : 0 ≤ δy) (hc : 0 ≤ δc)
    (hB : 1 ≤ B) (hη : newLoss δx δy δc ≤ η)
    (herr : err ≤ 10 * (13 * B * δx + 2 * B * δy + 9 * δc)) : err ≤ 52000 * B * η := by
  have hp : 0 ≤ 1040 * B := by linarith
  calc
    err ≤ 1040 * B * oldLoss δx δy δc := herr.trans (rejected_le_old hy hc hB)
    _ ≤ 1040 * B * (50 * η) :=
      mul_le_mul_of_nonneg_left
        ((old_le_new hc).trans (mul_le_mul_of_nonneg_left hη (by norm_num))) hp
    _ = _ := by ring

end Papers.LowTotalDegree.BCSHalting.RecoveryWeights
