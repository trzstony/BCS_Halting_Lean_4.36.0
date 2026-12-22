module

public import Papers.LowTotalDegree.BCSHalting.EJCompressedFixedFields
public import Papers.LowTotalDegree.BCSHalting.EJProjectionReciprocity
public import Papers.LowTotalDegree.BCSHalting.EJOrbitMovement
public import Papers.LowTotalDegree.BCSHalting.EJDiagonalAssembly
import Mathlib.Tactic

/-! The 3/8 movement conclusion of Ershov–Jaikin-Zapirain
Theorem 5.5 for the actual six-vertex elementary block system in
characteristic two, and its 1/8 block-root consequence. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.EJVertexMovement

open EJConcreteGraph EJGraphSix EJGraphCompression EJFixedFields EJCompressedFixedFields
open EJProjectionReciprocity EJDiagonalAssembly CorrectedCodeMatrixAction HilbertSubgroupProjection
open EJKazhdanScalars
open scoped BigOperators InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {I A : Type} [Fintype I] [DecidableEq I] [Ring A] [CharP A 2]
variable (color : I → Fin 3) (U : elementary I A →* H ≃ₗᵢ[ℝ] H)

omit [CompleteSpace H] [CharP A 2] in
theorem consta_orthogonal (hSurj : Function.Surjective color) (v : H)
    (hv : v ∈ (fixed U ⊤)ᗮ) :
    const v ∈ ((constantFields : Submodule ℝ (Fields H)) ⊓ vertexFields color U)ᗮ := by
  apply (Submodule.mem_orthogonal _ _).2
  intro w hw
  have hc : ∀ i : Vert, w i = w 0 := hw.1
  have he : w = const (w 0) := by
    apply WithLp.ofLp_injective
    funext i
    exact hc i
  have hFix : w 0 ∈ fixed U ⊤ := (constant_mem_vertexFields_iff color U hSurj _).1
    (he ▸ hw.2)
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro i _
  change ⟪w i, v⟫_ℝ = 0
  rw [hc i]
  exact (Submodule.mem_orthogonal _ _).1 hv _ hFix

theorem some_vertex_dist (hSurj : Function.Surjective color) (v : H)
    (hv : v ∈ (fixed U ⊤)ᗮ) :
    ∃ i : Vert, ‖v‖ ^ 2 / 13 ≤ ‖(fixed U (vertex color i))ᗮ.starProjection v‖ ^ 2 := by
  have ha := lower_projection_complement_in
    (constantFields : Submodule ℝ (Fields H)) (vertexFields color U) (closedFields color U)
    (constant_le_closed color U) (vertex_le_closed color U)
    (fun g hg => orthogonal_codistance color U hSurj ⟨g, hg⟩) (const v)
    (const_mem v) (consta_orthogonal color U hSurj v hv)
  have hn : ‖const v‖ ^ 2 = 6 * ‖v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    change (∑ _ : Vert, ‖v‖ ^ 2) = _
    simp
  rw [hn, PiLp.norm_sq_eq_of_L2] at ha
  have he : (∑ i, ‖(vertexFields color U)ᗮ.starProjection (const v) i‖ ^ 2) =
      ∑ i, ‖(fixed U (vertex color i))ᗮ.starProjection v‖ ^ 2 := by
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
    ∃ i : Vert, ∃ g ∈ vertex color i, (3 / 8 : ℝ) * ‖v‖ ≤ ‖U g v - v‖ := by
  obtain ⟨i, hi⟩ := some_vertex_dist color U hSurj v hv
  obtain ⟨g, hg, hm⟩ := EJOrbitMovement.vertex_from_distance U (vertex color i) v hi
  exact ⟨i, g, hg, hm⟩

theorem vertex_moves_free
    (U : elementary I MatrixMachineWitness.A →* H ≃ₗᵢ[ℝ] H) (hSurj : Function.Surjective color)
    (v : H) (hv : v ∈ (fixed U ⊤)ᗮ) : VertexMovement color U v := by
  obtain ⟨i, g, hg, hm⟩ := vertex_moves color U hSurj v hv
  exact ⟨rowColor i, midColor i, colColor i, row_ne_mid i, mid_ne_col i, row_ne_col i, g, hg, hm⟩

def threeColor (_hd : 3 ≤ Fintype.card I) (i : I) : Fin 3 :=
  if h : ((Fintype.equivFin I) i).val < 3 then ⟨_, h⟩ else 0

omit [DecidableEq I] in
theorem threeColor_surjective (hd : 3 ≤ Fintype.card I) :
    Function.Surjective (threeColor hd) := by
  intro c
  let j : Fin (Fintype.card I) := ⟨c.val, c.isLt.trans_le hd⟩
  refine ⟨(Fintype.equivFin I).symm j, ?_⟩
  rw [threeColor]
  simp [j, c.isLt]

/-- Only Kassabov's relative estimate remains as a premise in the
published exact finite-generator numerical bound. -/
theorem exact_diagonal_movement_of_relative (hd : 3 ≤ Fintype.card I)
    (U : elementary I MatrixMachineWitness.A →* H ≃ₗᵢ[ℝ] H) (v : H) (hv : v ∈ (fixed U ⊤)ᗮ)
    (hRel : RelativeMovement (threeColor hd) U v) :
    ∃ s : SigmaIndex I, diagonalConstant (Fintype.card I) * ‖v‖ ≤ move U v (sigma s) :=
  finite_generators_movement (threeColor hd) U v (threeColor_surjective hd)
    (vertex_moves_free (threeColor hd) U (threeColor_surjective hd) v hv) hRel

end Papers.LowTotalDegree.BCSHalting.EJVertexMovement
