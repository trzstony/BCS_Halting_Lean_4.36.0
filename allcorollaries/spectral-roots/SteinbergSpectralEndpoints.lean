import SteinbergPresentation
import ComplexRootSpectral
import AbstractRectanglePacking
import Mathlib.Tactic

/-! The rank-q bound for the actual Steinberg presentation and arbitrary
complex representations, with precisely the 18ε entry estimate as input. -/

noncomputable section

namespace HaltingLCS.SpectralRoots

open Papers.LowTotalDegree.BCSHalting.HilbertSubgroupProjection
open SteinbergPresentation
open scoped InnerProductSpace

variable {I A : Type} [Fintype I] [Ring A] [CharP A 2]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Only nonemptiness of the three blocks is used by the checked
six-vertex bound, so no balance hypothesis is necessary. -/
def threeColor (I : Type) [Fintype I] (i : I) : Fin 3 :=
  if h : ((Fintype.equivFin I) i).val < 3 then ⟨_, h⟩ else 0

theorem threeColor_surjective (hd : 3 ≤ Fintype.card I) :
    Function.Surjective (threeColor I) := by
  intro c
  let j : Fin (Fintype.card I) := ⟨c.val, c.isLt.trans_le hd⟩
  refine ⟨(Fintype.equivFin I).symm j, ?_⟩
  rw [threeColor]
  simp [j, c.isLt]

/-- The literal 144q coefficient in the uniform gap lemma, conditional
only on its first-assertion bound for actual roots. -/
theorem steinberg144_complex (hd : 3 ≤ Fintype.card I)
    (U : Steinberg I A →* H ≃ₗᵢ[ℂ] H) (v : H) (ε : ℝ) (hε : 0 ≤ ε)
    (hRoot : ∀ (i j : I) (hij : i ≠ j) (a : A), ‖U (gen i j hij a) v - v‖ ≤ 18*ε) :
    ‖(fixed U ⊤)ᗮ.starProjection v‖ ≤ 144*(Fintype.card I : ℝ)*ε := by
  let _ := InnerProductSpace.rclikeToReal ℂ H
  have hm := steinberg_distance_from_18 (realRootAction U) (threeColor I)
    (threeColor_surjective hd) v ε hε (by
      intro i j hij a
      exact hRoot i j hij a)
  simpa only [Submodule.starProjection_orthogonal_val, same_fixed_projection] using hm

end HaltingLCS.SpectralRoots
