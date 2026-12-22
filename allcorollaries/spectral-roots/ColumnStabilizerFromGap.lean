import ColumnStabilizerMovement
import RootUniformGap

/-! The direct §6.2 coordinate-stabilizer bounds from initial root tests. -/

noncomputable section
namespace HaltingLCS.SpectralRoots.ColumnStabilizerMovement

open AbstractColumnStabilizer RootSystem
open Papers.LowTotalDegree.BCSHalting.HilbertSubgroupProjection

variable {I A G : Type} [Group G] [Ring A] [Fintype I] [RootSystem I A G]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (U : G →* H ≃ₗᵢ[ℝ] H)

open Classical in
theorem diagonal_move_from_generators [CharP A 2] [Algebra (ZMod 2) A] [CompleteSpace H]
    (D : Set I) (E : Submodule (ZMod 2) A) (hq : 3 ≤ Fintype.card (Complement D))
    (hOne : (1 : A) ∈ E) (hGen : Algebra.adjoin (ZMod 2) (E : Set A) = ⊤)
    (v : H) (ε : ℝ) (hε : 0 ≤ ε)
    (hMove : ∀ i j : I, ∀ hij : i ≠ j, i ∉ D → j ∉ D → ∀ a ∈ E,
      ‖U (root i j hij a) v - v‖ ≤ ε)
    (g : G) (hg : g ∈ diagonal (A := A) D) :
    ‖U g v - v‖ ≤ Aq (Fintype.card (Complement D)) * ε := by
  classical
  let P : Subgroup G := diagonal (A := A) D
  let J := U.comp P.subtype
  let _ : RootSystem (Complement D) A P := diagonalRootSystem D
  have hD : ∀ i j : Complement D, ∀ hij : i ≠ j, ∀ a ∈ E,
      ‖J (root i j hij a) v - v‖ ≤ ε :=
    fun i j hij a ha => hMove i.val j.val _ i.property j.property a ha
  apply diagonal_move_from_entries U D hq v ε hε _ g hg
  intro i j hij hi hj a
  exact RootUniformGap.entry_eighteen J E hq hOne hGen v ε hε hD ⟨i,hi⟩ ⟨j,hj⟩
    (fun e => hij (congrArg Subtype.val e)) a

open Classical in
/-- The §6.2 coordinate-stabilizer conclusions from displacement only
on the given generating coefficient span, in the original action. -/
theorem coordinate_stabilizer_bounds [CharP A 2] [Algebra (ZMod 2) A] [CompleteSpace H]
    (D : Set I) (E : Submodule (ZMod 2) A) (hq : 3 ≤ Fintype.card (Complement D))
    (hOne : (1 : A) ∈ E) (hGen : Algebra.adjoin (ZMod 2) (E : Set A) = ⊤)
    (v : H) (ε : ℝ) (hε : 0 ≤ ε)
    (hMove : ∀ i j : I, ∀ hij : i ≠ j, j ∉ D → ∀ a ∈ E,
      ‖U (root i j hij a) v - v‖ ≤ ε) :
    let B := (Aq (Fintype.card (Complement D)) +
      (Fintype.card {i : I // i ∈ D} : ℝ) * (Fintype.card (Complement D) : ℝ) *
        Lq (Fintype.card (Complement D))) * ε
    (∀ g ∈ outside (A := A) D, ‖U g v - v‖ ≤ B) ∧
      ‖(fixed U (outside (A := A) D))ᗮ.starProjection v‖ ≤ B := by
  classical
  dsimp only
  have hUnit (i j : I) (hij : i ≠ j) (_hi : i ∈ D) (hj : j ∉ D) :
      ‖U (root i j hij (1 : A)) v - v‖ ≤ ε := hMove i j hij hj 1 hOne
  have hd := diagonal_move_from_generators U D E hq hOne hGen v ε hε
    (fun i j hij _ hj => hMove i j hij hj)
  exact ⟨outside_move U D hq v ε hUnit hd, outside_distance U D hq v ε hUnit hd⟩

open Classical in
theorem coordinate_stabilizer_bounds_complex {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [CharP A 2] [Algebra (ZMod 2) A]
    (D : Set I) (E : Submodule (ZMod 2) A) (hq : 3 ≤ Fintype.card (Complement D))
    (hOne : (1 : A) ∈ E) (hGen : Algebra.adjoin (ZMod 2) (E : Set A) = ⊤)
    (π : G →* K ≃ₗᵢ[ℂ] K) (v : K) (ε : ℝ) (hε : 0 ≤ ε)
    (hMove : ∀ i j : I, ∀ hij : i ≠ j, j ∉ D → ∀ a ∈ E,
      ‖π (root i j hij a) v - v‖ ≤ ε) :
    let B := (Aq (Fintype.card (Complement D)) +
      (Fintype.card {i : I // i ∈ D} : ℝ) * (Fintype.card (Complement D) : ℝ) *
        Lq (Fintype.card (Complement D))) * ε
    (∀ g ∈ outside (A := A) D, ‖π g v - v‖ ≤ B) ∧
      ‖(fixed π (outside (A := A) D))ᗮ.starProjection v‖ ≤ B := by
  let _ := InnerProductSpace.rclikeToReal ℂ K
  have h := coordinate_stabilizer_bounds (realRootAction π) D E hq hOne hGen v ε hε hMove
  simpa only [realRootAction_apply, Submodule.starProjection_orthogonal_val,
    same_fixed_projection] using h

end HaltingLCS.SpectralRoots.ColumnStabilizerMovement
