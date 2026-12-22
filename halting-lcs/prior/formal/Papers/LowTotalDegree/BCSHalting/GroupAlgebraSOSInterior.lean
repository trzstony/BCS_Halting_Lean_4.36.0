module

public import Papers.LowTotalDegree.BCSHalting.GroupAlgebraSOSOrderUnit
import Mathlib.Tactic

/-! A line segment of explicit positive length in every Hermitian
direction, retaining the finite support bound for the square roots. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.GroupAlgebraSOSInterior

open ComplexGroupAlgebraStar GroupAlgebraSOSOrderUnit
open scoped ComplexGroupAlgebraStar

variable {G : Type} [Group G]

theorem one_algebraic_interior (x : Alg G) (hx : star x = x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| < ε →
      SupportedSOS ({1} ∪ ↑x.coeff.support) ((1 : Alg G) + t • x) := by
  let M := orderUnitBound x
  have hM : 0 < M := orderUnitBound_pos x
  have ho : SupportedSOS ({1} ∪ ↑x.coeff.support) (1 : Alg G) :=
    GroupAlgebraSOSOrderUnit.one (Or.inl rfl)
  refine ⟨1 / M, div_pos (by norm_num) hM, ?_⟩
  intro t ht
  have hb : |t| * M ≤ 1 := ((lt_div_iff₀ hM).mp ht).le
  by_cases h : 0 ≤ t
  · rw [abs_of_nonneg h] at hb
    have H := (ho.smul (1 - t * M) (sub_nonneg.mpr hb)).add
      ((supported_orderUnit_plus x hx).smul t h)
    rw [smul_add, smul_smul, ← add_assoc, ← add_smul, sub_add_cancel, one_smul] at H
    exact H
  · rw [abs_of_neg (lt_of_not_ge h)] at hb
    have H := (ho.smul (1 - (-t) * M) (sub_nonneg.mpr hb)).add
      ((supported_orderUnit_minus x hx).smul (-t) (by linarith))
    rw [smul_sub, smul_smul, ← add_sub_assoc, ← add_smul, sub_add_cancel,
      one_smul, neg_smul, sub_neg_eq_add] at H
    exact H

end Papers.LowTotalDegree.BCSHalting.GroupAlgebraSOSInterior
