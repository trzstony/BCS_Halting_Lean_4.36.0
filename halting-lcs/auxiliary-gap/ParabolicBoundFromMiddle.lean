import ParabolicTriangularGap
import ParabolicMiddleMovement
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace HaltingLCS.AuxiliaryGap.Parabolic

open Papers.LowTotalDegree.BCSHalting.HilbertSubgroupProjection
open HaltingLCS.SpectralRoots (realRootAction same_fixed_projection)
open HaltingLCS.SpectralRoots.SteinbergPresentation (Steinberg gen)
open HaltingLCS.SpectralRoots.ColumnStabilizerMovement (Aq fixed_distance_of_uniform_move)

noncomputable section

variable {I A G : Type} [Fintype I] [Ring A] [Group G]
variable (color : I → Fin 3) [OrderedRoots I A G color]

def MiddlePresentation (ψ : Steinberg (Row color 1) A →* G) : Prop :=
  ∀ i j : Row color 1, ∀ hij : i ≠ j, ∀ a : A,
    ψ (gen i j hij a) = root i.val j.val (fun he => hij (Subtype.ext he)) a

theorem middle_range (ψ : Steinberg (Row color 1) A →* G)
    (hψ : MiddlePresentation color ψ) : ψ.range = block (A := A) color 1 1 := by
  rw [ParabolicMiddleMovement.range_eq_root_closure]
  unfold block
  congr 1
  ext g
  constructor
  · rintro ⟨i,j,hij,a,rfl⟩
    exact ⟨i.val,j.val,fun he => hij (Subtype.ext he),a,i.property,j.property,hψ i j hij a⟩
  · rintro ⟨i,j,hij,a,hi,hj,rfl⟩
    let hi' : Row color 1 := ⟨i,hi⟩
    let hj' : Row color 1 := ⟨j,hj⟩
    have h : (hi' : Row color 1) ≠ hj' := fun he => hij (congrArg Subtype.val he)
    exact ⟨hi',hj',h,a,(hψ hi' hj' h a).symm⟩

variable [CharP A 2] [Algebra (ZMod 2) A]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The whole §6.2 triangular displacement and residual estimate on
the original complex representation, from only ordered roots and a
homomorphism on the already presented middle-block Steinberg group. -/
theorem triangular_bounds_complex (ψ : Steinberg (Row color 1) A →* G)
    (hψ : MiddlePresentation color ψ) (E : Submodule (ZMod 2) A)
    (hq : 3 ≤ Fintype.card (Row color 1)) (hLast : Fintype.card (Row color 2) = 1)
    (hOne : (1 : A) ∈ E) (hGen : Algebra.adjoin (ZMod 2) (E : Set A) = ⊤)
    (π : G →* K ≃ₗᵢ[ℂ] K) (v : K) (ε : ℝ) (hε : 0 ≤ ε)
    (hMiddle : ∀ i j : I, ∀ hij : i ≠ j, color i = 1 → color j = 1 → ∀ a ∈ E,
      ‖π (root i j hij a) v - v‖ ≤ ε)
    (hUnitL : ∀ i j : I, ∀ hij : i ≠ j, color i = 0 → color j = 1 →
      ‖π (root i j hij (1 : A)) v - v‖ ≤ ε)
    (hUnitR : ∀ i j : I, ∀ hij : i ≠ j, color i = 1 → color j = 2 →
      ‖π (root i j hij (1 : A)) v - v‖ ≤ ε) :
    let B := budget (Fintype.card (Row color 0)) (Fintype.card (Row color 1)) * ε
    (∀ g ∈ triangular (A := A) color, ‖π g v - v‖ ≤ B) ∧
      ‖(fixed π (triangular (A := A) color))ᗮ.starProjection v‖ ≤ B := by
  have hDiag (g : G) (hg : g ∈ block (A := A) color 1 1) :
      ‖π g v - v‖ ≤ Aq (Fintype.card (Row color 1)) * ε := by
    have hg' : g ∈ ψ.range := by rwa [middle_range color ψ hψ]
    refine ParabolicMiddleMovement.range_displacement_complex ψ E hq hOne hGen π v ε hε ?_ g hg'
    intro i j hij a ha
    rw [hψ i j hij a]
    exact hMiddle i.val j.val _ i.property j.property a ha
  let _ := InnerProductSpace.rclikeToReal ℂ K
  have h := triangular_move_from_diagonal color (realRootAction π) hq hLast v ε hUnitL hUnitR hDiag
  refine ⟨h, ?_⟩
  have hb := fixed_distance_of_uniform_move (realRootAction π) (triangular (A := A) color) v _ h
  simpa only [Submodule.starProjection_orthogonal_val, same_fixed_projection] using hb

end

end HaltingLCS.AuxiliaryGap.Parabolic
