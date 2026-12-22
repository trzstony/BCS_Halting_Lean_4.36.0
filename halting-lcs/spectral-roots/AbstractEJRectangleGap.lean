import AbstractEJVertexMovement
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Tactic

/-! The 1/8 relative bound for the six whole rectangles, in the
Steinberg-root image itself. -/

noncomputable section

namespace HaltingLCS.SpectralRoots.AbstractEJRectangleGap

open Papers.LowTotalDegree.BCSHalting
open AbstractEJRootBlocks AbstractEJGraph EJGraphSix
open HilbertSubgroupProjection RootSystem
open scoped Pointwise

variable {I A G : Type} [Group G] [Ring A] [RootSystem I A G] [CharP A 2]
variable (color : I → Fin 3)

theorem vertex_factors {b c e : Fin 3} (hbc : b ≠ c) (hce : c ≠ e) (hbe : b ≠ e)
    (j : I) (hj : color j = c) (g : G)
    (hg : g ∈ block (A := A) color b c ⊔ block (A := A) color c e) :
    ∃ x ∈ block (A := A) color b c, ∃ y ∈ block (A := A) color c e,
      ∃ z ∈ block (A := A) color b e, g = x * y * z := by
  let X := block (A := A) color b c
  let Y := block (A := A) color c e
  let Z := block (A := A) color b e
  have hh : X ⊔ Y = X ⊔ (Y ⊔ Z) := by
    apply le_antisymm
    · exact sup_le le_sup_left (le_sup_left.trans le_sup_right)
    · exact sup_le le_sup_left
        (sup_le le_sup_right (block_center_le_vertex (A := A) color hbc hce j hj))
  have hz : Y ≤ Subgroup.normalizer (Z : Set G) :=
    block_normalizes_of_separated (A := A) color hbe.symm hce.symm
  have hn : X ≤ Subgroup.normalizer ((Y ⊔ Z : Subgroup G) : Set G) :=
    block_normalizes_neighbor_center (A := A) color hbc hce hbe
  change g ∈ ((X ⊔ Y : Subgroup G) : Set G) at hg
  rw [hh, Subgroup.coe_mul_of_left_le_normalizer_right X (Y ⊔ Z) hn] at hg
  obtain ⟨x, hx, w, hw, rfl⟩ := hg
  change w ∈ ((Y ⊔ Z : Subgroup G) : Set G) at hw
  rw [Subgroup.coe_mul_of_left_le_normalizer_right Y Z hz] at hw
  obtain ⟨y, hy, z, hz', rfl⟩ := hw
  exact ⟨x, hx, y, hy, z, hz', (mul_assoc _ _ _).symm⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable (U : G →* H ≃ₗᵢ[ℝ] H)

omit [CompleteSpace H] in
theorem move_mul (x y : G) (v : H) : ‖U (x*y) v - v‖ ≤ ‖U x v - v‖ + ‖U y v - v‖ := by
  rw [act_mul]
  calc
    ‖U x (U y v) - v‖ = ‖(U x (U y v) - U x v) + (U x v - v)‖ := by
      rw [sub_add_sub_cancel]
    _ ≤ ‖U x (U y v) - U x v‖ + ‖U x v - v‖ := norm_add_le _ _
    _ = _ := by rw [← map_sub, (U x).norm_map, add_comm]

/-- Exactly the manuscript's six-rectangle inequality. Every group
hypothesis is a defining root relation or generation by the roots. -/
theorem distance_le_eight (hSurj : Function.Surjective color) (v : H) (η : ℝ)
    (hη : ∀ b c : Fin 3, b ≠ c → ∀ g ∈ block (A := A) color b c, ‖U g v - v‖ ≤ η) :
    ‖(fixed U ⊤)ᗮ.starProjection v‖ ≤ 8*η := by
  let w := (fixed U ⊤)ᗮ.starProjection v
  have hw : w ∈ (fixed U ⊤)ᗮ := (fixed U ⊤)ᗮ.starProjection_apply_mem v
  have hm (g : G) : ‖U g w - w‖ = ‖U g v - v‖ := by
    change ‖U g ((fixed U ⊤)ᗮ.starProjection v) - (fixed U ⊤)ᗮ.starProjection v‖ = _
    rw [Submodule.starProjection_orthogonal_val, map_sub]
    have hp : U g (expectation U ⊤ v) = expectation U ⊤ v :=
      (fixed U ⊤).starProjection_apply_mem v g (by trivial)
    change ‖U g v - U g (expectation U ⊤ v) - (v - expectation U ⊤ v)‖ = _
    rw [hp, sub_sub_sub_cancel_right]
  obtain ⟨i,g,hg,hgmove⟩ :=
    AbstractEJVertexMovement.vertex_moves (A := A) color U hSurj w hw
  obtain ⟨j,hj⟩ := hSurj (midColor i)
  obtain ⟨x,hx,y,hy,z,hz,rfl⟩ := vertex_factors (A := A) color
    (row_ne_mid i) (mid_ne_col i) (row_ne_col i) j hj g hg
  rw [hm] at hgmove
  have h1 := hη _ _ (row_ne_mid i) x hx
  have h2 := hη _ _ (mid_ne_col i) y hy
  have h3 := hη _ _ (row_ne_col i) z hz
  have hc := move_mul U (x*y) z v
  have hd := move_mul U x y v
  change ‖w‖ ≤ _
  linarith only [h1,h2,h3,hc,hd,hgmove]

end HaltingLCS.SpectralRoots.AbstractEJRectangleGap
