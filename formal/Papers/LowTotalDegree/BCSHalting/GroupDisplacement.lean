module
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic

/-! Telescoping displacement bounds for the elementary-block products in §6. -/
@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.GroupDisplacement
open scoped commutatorElement
variable {G H : Type} [Group G] [NormedAddCommGroup H] [NormedSpace ℂ H]

def displacement (U : G →* (H ≃ₗᵢ[ℂ] H)) (v : H) (g : G) : ℝ := ‖U g v - v‖

theorem mul_le (U : G →* (H ≃ₗᵢ[ℂ] H)) (v : H) (g h : G) :
    displacement U v (g * h) ≤ displacement U v g + displacement U v h := by
  unfold displacement
  rw [map_mul]
  change ‖U g (U h v) - v‖ ≤ _
  calc
    _ ≤ ‖U g (U h v) - U g v‖ + ‖U g v - v‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = _ := by rw [← map_sub, LinearIsometryEquiv.norm_map, add_comm]

theorem inv_eq (U : G →* (H ≃ₗᵢ[ℂ] H)) (v : H) (g : G) :
    displacement U v g⁻¹ = displacement U v g := by
  unfold displacement
  rw [← LinearIsometryEquiv.norm_map (U g) (U g⁻¹ v - v), map_sub]
  have he : U g (U g⁻¹ v) = v := by
    change (U g * U g⁻¹) v = v
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [he, norm_sub_rev]

theorem commutator_le (U : G →* (H ≃ₗᵢ[ℂ] H)) (v : H) (g h : G) :
    displacement U v ⁅g, h⁆ ≤ 2 * (displacement U v g + displacement U v h) := by
  rw [commutatorElement_def]
  calc
    _ ≤ displacement U v (g * h * g⁻¹) + displacement U v h⁻¹ := mul_le _ _ _ _
    _ ≤ (displacement U v (g * h) + displacement U v g⁻¹) + displacement U v h⁻¹ :=
      add_le_add (mul_le U v (g * h) g⁻¹) le_rfl
    _ ≤ ((displacement U v g + displacement U v h) + displacement U v g⁻¹) +
        displacement U v h⁻¹ := add_le_add (add_le_add (mul_le U v g h) le_rfl) le_rfl
    _ = _ := by rw [inv_eq, inv_eq]; ring

theorem prod_le (U : G →* (H ≃ₗᵢ[ℂ] H)) (v : H) (gs : List G) :
    displacement U v gs.prod ≤ (gs.map (displacement U v)).sum := by
  induction gs with
  | nil => simp [displacement]
  | cons g gs ih =>
    simp only [List.prod_cons, List.map_cons, List.sum_cons]
    exact (mul_le U v g gs.prod).trans (add_le_add_right ih _)

theorem prod_le_length_mul (U : G →* (H ≃ₗᵢ[ℂ] H)) (v : H) (gs : List G)
    (c : ℝ) (h : ∀ g ∈ gs, displacement U v g ≤ c) :
    displacement U v gs.prod ≤ gs.length * c := by
  apply (prod_le U v gs).trans
  induction gs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [add_mul, one_mul, add_comm (_ * c) c]
    exact add_le_add (h g (by simp)) (ih (by intro a ha; exact h a (by simp [ha])))

end Papers.LowTotalDegree.BCSHalting.GroupDisplacement
