module

public import Papers.LowTotalDegree.BCSHalting.CVYFullAugmentationGroup
public import Papers.LowTotalDegree.BCSHalting.CVYFullResourceGrowth
import Mathlib.Tactic

/-! End-to-end binary augmentation with named generators fixed. The base
presentation and bounded-length stability are the only mathematical inputs;
the new support, law, complexity, and coefficient-one formula are outputs. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYFullBinaryEndToEnd

open Finset CVYFullWordWalk CVYFullRetainedScore CVYFullBinaryBridge
open CVYFullTerminalSupport CVYFullCoefficientOne CVYFullAugmentation
open CVYFullAugmentationGroup CVYFullResourceGrowth
open scoped BigOperators

variable {S R : Type} [Fintype S] [Fintype R] [Nonempty S]

theorem binary_from_bounded_length (k : ℕ) (hk : 0 < k) (gen : S ↪ Binary k)
    (hgen : ∀ s, gen s ≠ 0) (words : R → Word S) (ν : R → ℝ)
    (hν : ∀ r, 0 < ν r) (hν₁ : ∑ r, ν r = 1)
    (hword : ∀ r, words r ≠ []) (hsquare : ∀ s, ∃ r, words r = square s)
    (C₁ : ℝ) (hC : 0 ≤ C₁) (L : ℕ) (hL : 0 < L) (hLen : ∀ r, (words r).length ≤ L)
    (hBase : BaseBound gen words ν C₁) (a : ℕ)
    (hSize : Fintype.card S + Fintype.card R ≤ (k + 1) ^ a)
    (oldId : PresentedGroup (oldRelators words) ≃* Multiplicative (Binary k))
    (oldGen : ∀ s, oldId (PresentedGroup.of s) = Multiplicative.ofAdd (gen s)) :
    ∃ law : EnlargedLaw gen words C₁ L,
      ∃ id : PresentedGroup (newRelators law.support) ≃* Multiplicative (Binary k),
        (∀ s, id (PresentedGroup.of s) = Multiplicative.ofAdd (gen s)) ∧
        Fintype.card S + law.support.card ≤ (k + 1) ^ (a + 2 + (a + 4) * (24 * scale C₁ L)) ∧
        ∀ w ∈ law.support,
          w.length ≤ 2 + (4 * L * scale C₁ L) * (3 + a * Nat.clog 2 (k + 1)) := by
  obtain ⟨law⟩ := enlarge_binary k hk gen hgen words ν hν hν₁ hword hsquare C₁ hC L hL hLen hBase
  let id := (presentedEquiv gen words C₁ L law).trans oldId
  refine ⟨law, id, ?_, ?_, ?_⟩
  · intro s
    change oldId (presentedEquiv gen words C₁ L law (PresentedGroup.of s)) = _
    rw [presentedEquiv_generator, oldGen]
  · refine (Nat.add_le_add_left law.cardinality _).trans ?_
    exact polynomial_size (Fintype.card S) (Fintype.card R) k a (24 * scale C₁ L) hk hSize
  · intro w hw
    refine (law.length w hw).trans ?_
    exact logarithmic_length (Fintype.card S) k a (scale C₁ L) L
      ((Nat.le_add_right _ _).trans hSize)

end Papers.LowTotalDegree.BCSHalting.CVYFullBinaryEndToEnd
