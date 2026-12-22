module

public import Papers.LowTotalDegree.BCSHalting.CVYFullAugmentation
public import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Tactic

/-! Adding the supported terminal words preserves the actual presented
group, through the identity on its named generators. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYFullAugmentationGroup

open Finset CVYFullWordWalk CVYFullBinaryBridge CVYFullAugmentation

variable {S R F : Type} [Fintype S] [Fintype R] [Ring F]

def canonical (w : Word S) : FreeGroup S := eval FreeGroup.of w

def oldRelators (words : R → Word S) : Set (FreeGroup S) := Set.range (canonical ∘ words)

def newRelators (support : Finset (Word S)) : Set (FreeGroup S) :=
  canonical '' (support : Set (Word S))

theorem same_normal_closure (gen : S → F) (words : R → Word S) (C₁ : ℝ) (L : ℕ)
    (law : EnlargedLaw gen words C₁ L) :
    Subgroup.normalClosure (newRelators law.support) =
      Subgroup.normalClosure (oldRelators words) := by
  apply le_antisymm
  · apply Subgroup.normalClosure_le_normal
    intro x hx
    obtain ⟨w, hw, rfl⟩ := hx
    let P := PresentedGroup (oldRelators words)
    let f : S → P := PresentedGroup.of
    have hMap (v : Word S) : PresentedGroup.mk (oldRelators words) (canonical v) = eval f v :=
      eval_map (PresentedGroup.mk (oldRelators words)) FreeGroup.of v
    have hOld (r : R) : eval f (words r) = 1 := by
      rw [← hMap]
      exact PresentedGroup.one_of_mem ⟨r, rfl⟩
    have hh := (law.same_models P f).mp hOld w hw
    exact PresentedGroup.mk_eq_one_iff.mp ((hMap w).trans hh)
  · apply Subgroup.normalClosure_mono
    rintro x ⟨r, rfl⟩
    exact ⟨words r, law.retains r, rfl⟩

/-- This equivalence fixes each named generator. -/
def presentedEquiv (gen : S → F) (words : R → Word S) (C₁ : ℝ) (L : ℕ)
    (law : EnlargedLaw gen words C₁ L) :
    PresentedGroup (newRelators law.support) ≃* PresentedGroup (oldRelators words) :=
  QuotientGroup.quotientMulEquivOfEq (same_normal_closure gen words C₁ L law)

theorem presentedEquiv_generator (gen : S → F) (words : R → Word S) (C₁ : ℝ) (L : ℕ)
    (law : EnlargedLaw gen words C₁ L) (s : S) :
    presentedEquiv gen words C₁ L law (PresentedGroup.of s) = PresentedGroup.of s :=
  QuotientGroup.quotientMulEquivOfEq_mk (same_normal_closure gen words C₁ L law) (FreeGroup.of s)

end Papers.LowTotalDegree.BCSHalting.CVYFullAugmentationGroup
