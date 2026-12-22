module

public import Papers.LowTotalDegree.BCSHalting.CVYBaseRelatorLaw
public import Papers.LowTotalDegree.BCSHalting.CVYBasePresentedGroup
import Mathlib.Tactic

/-! The generators and words of the exact four-experiment base law
give a presentation of the binary vector group. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYBase

open Matrix Finset CVY CVYFullWordWalk

section ExactBase
variable (k : ℕ) [Fintype (BitField 3200 k)] [DecidableEq (BitField 3200 k)]

local notation "F₀" => BitField 3200 k
local notation "M₀" => bitOuterDim k
local notation "S₀" => bitInnerDim k

theorem concreteParitySet_uses (hk : 0 < k) (J : ℕ) (r : BaseWord k)
    (hr : r ∈ concreteParitySet k hk) :
    usesGenerators (baseGenerators (concreteInitialVectors k) J) r := by
  classical
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hr
  have hm := (mem_filter.mp hx).2
  unfold parityWordLaw at hm
  obtain ⟨test, _, hm⟩ := (PMF.mem_support_bind_iff _ _ _).mp hm
  have hi (a : InitialMaskIndex k) (ha : concreteInitialLabel k a ≠ 0) :
      concreteInitialLabel k a ∈ baseGenerators (concreteInitialVectors k) J :=
    mem_union_left _ (initial_mem (concreteInitialLabel_mem k a ha) ha)
  rcases test with ⟨a, b, t⟩ | ⟨a, i⟩
  · unfold comparisonWordLaw at hm
    obtain ⟨w, t₁, u, he⟩ := maskWordLaw_support k _ _ _ _ x hm
    rw [he]
    apply parityWord_uses
    · exact hi (.inl (a, _))
    · exact hi (.inl (a, _))
    · exact hi (.inr (.inl (b, _)))
    · exact hi (.inr (.inl (b, _)))
  · unfold comparisonWordLaw at hm
    obtain ⟨w, t, u, he⟩ := maskWordLaw_support k _ _ _ _ x hm
    rw [he]
    apply parityWord_uses
    · exact hi (.inl (a, _))
    · exact hi (.inl (a, _))
    · exact hi (.inr (.inr (i, _)))
    · exact hi (.inr (.inr (i, _)))

theorem concreteBase_identification (hk : 0 < k) (J : ℕ) (hJ : 1 ≤ J) :
    ∃ e : PresentedGroup (basePresentedRelators (concreteInitialVectors k) J
      (concreteParitySet k hk)) ≃* Multiplicative (Binary k),
      ∀ s, e (PresentedGroup.of s) = label k s.val :=
  basePresentedGroup_identification _ hJ _ (concreteParitySet_valid k hk)
    (relationSet_uses _ hJ _ (concreteParitySet_uses k hk J))

end ExactBase

end Papers.LowTotalDegree.BCSHalting.CVYBase
