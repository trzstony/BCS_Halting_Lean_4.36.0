import SteinbergRoots
import Mathlib.Tactic

/-! Direct two-entry column and shear identities of §6.1 Step 1. The
spectral law can be taken on the parameter group without requiring
faithfulness of this parameterization in a representation. -/

namespace HaltingLCS.SpectralRoots

open RootSystem


variable {I A G : Type} [Ring A] [Group G] [RootSystem I A G]

def twoColumn (i k j : I) (hi : i ≠ j) (hk : k ≠ j) :
    Multiplicative (A × A) →* G where
  toFun b := root i j hi b.toAdd.1 * root k j hk b.toAdd.2
  map_one' := by
    change root i j hi (0 : A) * root k j hk (0 : A) = 1
    rw [root_zero, root_zero, mul_one]
  map_mul' x y := by
    change root i j hi (x.toAdd.1+y.toAdd.1) * root k j hk (x.toAdd.2+y.toAdd.2) =
      (root i j hi x.toAdd.1 * root k j hk x.toAdd.2) *
        (root i j hi y.toAdd.1 * root k j hk y.toAdd.2)
    rw [root_add, root_add]
    exact ((root_commute k j i j hk hi hi.symm hk.symm x.toAdd.2 y.toAdd.1).mul_mul_mul_comm
      (root i j hi x.toAdd.1) (root k j hk y.toAdd.2)).symm

theorem twoColumn_swap (i k j : I) (hi : i ≠ j) (hk : k ≠ j) (b₁ b₂ : A) :
    twoColumn i k j hi hk (Multiplicative.ofAdd (b₁,b₂)) =
      twoColumn k i j hk hi (Multiplicative.ofAdd (b₂,b₁)) :=
  (root_commute i j k j hi hk hk.symm hi.symm b₁ b₂).eq

theorem shear_first (i k j : I) (hi : i ≠ j) (hk : k ≠ j) (hik : i ≠ k)
    (a b₁ b₂ : A) :
    root i k hik a * twoColumn i k j hi hk (Multiplicative.ofAdd (b₁,b₂)) *
      (root i k hik a)⁻¹ =
      twoColumn i k j hi hk (Multiplicative.ofAdd (b₁ + a*b₂,b₂)) := by
  let s : G := root i k hik a
  let x : G := root i j hi b₁
  let y : G := root k j hk b₂
  have hx : Commute s x := root_commute _ _ _ _ _ _ hik.symm hi.symm _ _
  have hy : Papers.LowTotalDegree.BCSHalting.EJClassTwoAngle.commutator s y = root i j hi (a*b₂) := root_chain i k j hik hk hi a b₂
  change s * (x*y) * s⁻¹ = root i j hi (b₁ + a*b₂) * y
  calc
    _ = (s*x) * y * s⁻¹ := by simp only [mul_assoc]
    _ = (x*s) * y * s⁻¹ := by rw [hx.eq]
    _ = x * (Papers.LowTotalDegree.BCSHalting.EJClassTwoAngle.commutator s y) * y := by unfold Papers.LowTotalDegree.BCSHalting.EJClassTwoAngle.commutator; group
    _ = _ := by rw [hy, root_add]

theorem shear_second (i k j : I) (hi : i ≠ j) (hk : k ≠ j) (hik : i ≠ k)
    (a b₁ b₂ : A) :
    root k i hik.symm a * twoColumn i k j hi hk (Multiplicative.ofAdd (b₁,b₂)) *
      (root k i hik.symm a)⁻¹ =
      twoColumn i k j hi hk (Multiplicative.ofAdd (b₁,b₂ + a*b₁)) := by
  rw [twoColumn_swap i k j hi hk b₁ b₂, shear_first k i j hk hi hik.symm,
    ← twoColumn_swap i k j hi hk b₁ (b₂ + a*b₁)]

end HaltingLCS.SpectralRoots
