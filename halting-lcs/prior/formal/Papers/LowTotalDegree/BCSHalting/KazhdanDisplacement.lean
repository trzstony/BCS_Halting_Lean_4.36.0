module

public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! The fixed-vector displacement estimate used in the Kazhdan argument.
The group's positive Kazhdan constant is a separate mathematical input. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.KazhdanDisplacement

variable {G S H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]

theorem displacement_bound (U : G → H ≃ₗᵢ[ℂ] H) (gen : S → G)
    (v vfix : H) (hfix : ∀ g, U g vfix = vfix)
    (κ δ : ℝ) (hκ : 0 < κ)
    (hlower : ∃ s, κ * ‖v - vfix‖ ≤ ‖U (gen s) (v - vfix) - (v - vfix)‖)
    (hupper : ∀ s, ‖U (gen s) v - v‖ ≤ δ) (g : G) :
    ‖U g v - v‖ ≤ 2 * δ / κ := by
  have he (a : G) : U a v - v = U a (v - vfix) - (v - vfix) := by
    rw [map_sub, hfix]
    abel
  obtain ⟨s, hs⟩ := hlower
  have hdist : ‖v - vfix‖ ≤ δ / κ := by
    apply (le_div_iff₀ hκ).mpr
    rw [mul_comm, ← he] at hs
    exact hs.trans (hupper s)
  rw [he]
  calc
    _ ≤ ‖U g (v - vfix)‖ + ‖v - vfix‖ := norm_sub_le _ _
    _ = 2 * ‖v - vfix‖ := by rw [LinearIsometryEquiv.norm_map, two_mul]
    _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hdist (by norm_num)

end Papers.LowTotalDegree.BCSHalting.KazhdanDisplacement
