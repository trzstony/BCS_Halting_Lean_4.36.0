module

public import Papers.LowTotalDegree.BCSHalting.EJElementaryBlocks
public import Papers.LowTotalDegree.BCSHalting.EJVertexCodistance
public import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Tactic

/-! The normalized vertex estimates and three-factor decomposition
for the genuine block root groups, before the six-vertex graph step. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.EJElementaryVertex

open EJElementaryBlocks CorrectedCodeMatrixAction HilbertSubgroupProjection
open scoped Pointwise

variable {I A K : Type} [Fintype I] [DecidableEq I] [Ring A] [CharP A 2]
variable (color : I → K)

theorem vertex_factors {b c e : K} (hbc : b ≠ c) (hce : c ≠ e) (hbe : b ≠ e)
    (j : I) (hj : color j = c) (g : elementary I A)
    (hg : g ∈ block color b c ⊔ block color c e) :
    ∃ x ∈ block color b c, ∃ y ∈ block color c e, ∃ z ∈ block color b e, g = x * y * z := by
  let X := block (A := A) color b c
  let Y := block (A := A) color c e
  let Z := block (A := A) color b e
  have hh : X ⊔ Y = X ⊔ (Y ⊔ Z) := by
    apply le_antisymm
    · exact sup_le le_sup_left (le_sup_left.trans le_sup_right)
    · exact sup_le le_sup_left (sup_le le_sup_right (block_center_le_vertex color hbc hce j hj))
  have hz : Y ≤ Subgroup.normalizer (Z : Set _) :=
    block_normalizes_of_separated color hbe.symm hce.symm
  have hn : X ≤ Subgroup.normalizer ((Y ⊔ Z : Subgroup _) : Set _) :=
    block_normalizes_neighbor_center color hbc hce hbe
  change g ∈ ((X ⊔ Y : Subgroup _) : Set _) at hg
  rw [hh, Subgroup.coe_mul_of_left_le_normalizer_right X (Y ⊔ Z) hn] at hg
  obtain ⟨x, hx, w, hw, rfl⟩ := hg
  change w ∈ ((Y ⊔ Z : Subgroup _) : Set _) at hw
  rw [Subgroup.coe_mul_of_left_le_normalizer_right Y Z hz] at hw
  obtain ⟨y, hy, z, hz', rfl⟩ := hw
  exact ⟨x, hx, y, hy, z, hz', (mul_assoc _ _ _).symm⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable (U : elementary I A →* H ≃ₗᵢ[ℝ] H)

theorem four_edge_bound
    {b c e : K} (hbc : b ≠ c) (hce : c ≠ e) (hbe : b ≠ e) (j : I) (hj : color j = c)
    (a₁ a₂ a₃ a₄ : H)
    (h₁ : a₁ ∈ fixed U (block color b c ⊔ block color b e))
    (h₂ : a₂ ∈ fixed U (block color c e ⊔ block color b e))
    (h₃ : a₃ ∈ fixed U (block color b c)) (h₄ : a₄ ∈ fixed U (block color c e))
    (h₁' : a₁ ∈ (fixed U (block color b c ⊔ block color c e))ᗮ)
    (h₃' : a₃ ∈ (fixed U (block color b c ⊔ block color c e))ᗮ) :
    ‖a₁ + a₂ + a₃ + a₄‖ ^ 2 ≤ 2 * (‖a₁‖ ^ 2 + ‖a₂‖ ^ 2 + ‖a₃‖ ^ 2 + ‖a₄‖ ^ 2) :=
  EJVertexCodistance.four_edge_bound U _ _ _
    (block_center_le_vertex color hbc hce j hj)
    (block_normalizes_neighbor_center color hbc hce hbe)
    (block_normalizes_of_separated color hbc.symm hbe.symm)
    (block_normalizes_of_separated color hbe.symm hce.symm)
    a₁ a₂ a₃ a₄ h₁ h₂ h₃ h₄ h₁' h₃'

theorem two_edge_bound
    {b c e : K} (hbc : b ≠ c) (hce : c ≠ e) (hbe : b ≠ e) (j : I) (hj : color j = c)
    (a₁ a₂ : H) (h₁ : a₁ ∈ fixed U (block color b c))
    (h₂ : a₂ ∈ fixed U (block color c e))
    (h₁' : a₁ ∈ (fixed U (block color b e))ᗮ) :
    ‖a₁ + a₂‖ ^ 2 ≤ (1 + 1 / Real.sqrt 2) * (‖a₁‖ ^ 2 + ‖a₂‖ ^ 2) :=
  EJVertexCodistance.two_edge_bound U _ _ _ h₂
    (vertex_projection_bound color U hbc hce hbe j hj _ h₁ h₁')

end Papers.LowTotalDegree.BCSHalting.EJElementaryVertex
