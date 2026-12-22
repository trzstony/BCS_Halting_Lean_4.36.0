import AbstractEJCompressedFields
import Papers.LowTotalDegree.BCSHalting.EJProjectionReciprocity
import Papers.LowTotalDegree.BCSHalting.EJOrbitMovement
import Mathlib.Tactic

/-! The 3/8 movement conclusion of Ershov–Jaikin-Zapirain
Theorem 5.5 for the abstract six-vertex root system in
characteristic two, and its 1/8 block-root consequence. -/

noncomputable section
namespace HaltingLCS.SpectralRoots.AbstractEJVertexMovement

open Papers.LowTotalDegree.BCSHalting

open AbstractEJGraph EJGraphSix EJGraphCompression AbstractEJFixedFields AbstractEJCompressedFields
open EJProjectionReciprocity HilbertSubgroupProjection
open EJKazhdanScalars
open scoped BigOperators InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {I A G : Type} [Group G] [Ring A] [RootSystem I A G] [CharP A 2]
variable (color : I → Fin 3) (U : G →* H ≃ₗᵢ[ℝ] H)

omit [CompleteSpace H] [CharP A 2] in
theorem consta_orthogonal (hSurj : Function.Surjective color) (v : H)
    (hv : v ∈ (fixed U ⊤)ᗮ) :
    const v ∈ ((constantFields : Submodule ℝ (Fields H)) ⊓ vertexFields (A := A) color U)ᗮ := by
  apply (Submodule.mem_orthogonal _ _).2
  intro w hw
  have hc : ∀ i : Vert, w i = w 0 := hw.1
  have he : w = const (w 0) := by
    apply WithLp.ofLp_injective
    funext i
    exact hc i
  have hFix : w 0 ∈ fixed U ⊤ := (constant_mem_vertexFields_iff (A := A) color U hSurj _).1
    (he ▸ hw.2)
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro i _
  change ⟪w i, v⟫_ℝ = 0
  rw [hc i]
  exact (Submodule.mem_orthogonal _ _).1 hv _ hFix

theorem some_vertex_dist (hSurj : Function.Surjective color) (v : H)
    (hv : v ∈ (fixed U ⊤)ᗮ) :
    ∃ i : Vert, ‖v‖ ^ 2 / 13 ≤ ‖(fixed U (vertex (A := A) color i))ᗮ.starProjection v‖ ^ 2 := by
  have ha := lower_projection_complement_in
    (constantFields : Submodule ℝ (Fields H)) (vertexFields (A := A) color U) (closedFields (A := A) color U)
    (constant_le_closed (A := A) color U) (vertex_le_closed (A := A) color U)
    (fun g hg => orthogonal_codistance (A := A) color U hSurj ⟨g, hg⟩) (const v)
    (const_mem v) (consta_orthogonal (A := A) color U hSurj v hv)
  have hn : ‖const v‖ ^ 2 = 6 * ‖v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    change (∑ _ : Vert, ‖v‖ ^ 2) = _
    simp
  rw [hn, PiLp.norm_sq_eq_of_L2] at ha
  have he : (∑ i, ‖(vertexFields (A := A) color U)ᗮ.starProjection (const v) i‖ ^ 2) =
      ∑ i, ‖(fixed U (vertex (A := A) color i))ᗮ.starProjection v‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [vertex_projection_complement_apply]
    rfl
  rw [he] at ha
  by_contra! h
  have hs := Finset.sum_lt_sum_of_nonempty
    (show (Finset.univ : Finset Vert).Nonempty from Finset.univ_nonempty)
    (fun i _ => h i)
  have hConst : (∑ _ : Vert, ‖v‖ ^ 2 / 13) = 6 * ‖v‖ ^ 2 / 13 := by
    simp
    ring
  rw [hConst] at hs
  exact (not_lt_of_ge ha) hs

theorem vertex_moves (hSurj : Function.Surjective color) (v : H)
    (hv : v ∈ (fixed U ⊤)ᗮ) :
    ∃ i : Vert, ∃ g ∈ vertex (A := A) color i, (3 / 8 : ℝ) * ‖v‖ ≤ ‖U g v - v‖ := by
  obtain ⟨i, hi⟩ := some_vertex_dist (A := A) color U hSurj v hv
  obtain ⟨g, hg, hm⟩ := EJOrbitMovement.vertex_from_distance U (vertex (A := A) color i) v hi
  exact ⟨i, g, hg, hm⟩

end HaltingLCS.SpectralRoots.AbstractEJVertexMovement
