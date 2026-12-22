module

public import Papers.LowTotalDegree.BCSHalting.CVYBaseUnconditionalBound
public import Papers.LowTotalDegree.BCSHalting.CVYFullBinaryEndToEnd
import Mathlib.Tactic

/-! The unconditional manuscript corollary for stable presentations of
binary vector spaces, with constants uniform in rank and matrix dimension. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYFullManuscript

open Matrix Finset CVY CVYFullWordWalk CVYFullSpectralAmbientSlice
open CVYFullBinaryEndToEnd CVYFullAugmentationGroup CVYFullCoefficientOne
open scoped BigOperators Matrix.Norms.Frobenius

local notation "Binary" => CVYBase.Binary

/-- A concrete finite presentation, a full-support law on its relators,
and same-dimension coefficient-one stability. -/
structure StablePresentation (k cardinalExponent lengthOffset lengthSlope : ℕ) where
  generators : Finset (Binary k)
  generators_nonempty : generators.Nonempty
  zero_excluded : (0 : Binary k) ∉ generators
  relators : Finset (Word (↑generators))
  weight : Word (↑generators) → ℝ
  full_support : ∀ w ∈ relators, 0 < weight w
  probability : (∑ w ∈ relators, weight w) = 1
  groupIso : PresentedGroup (newRelators relators) ≃* Multiplicative (Binary k)
  generator_image : ∀ s, groupIso (PresentedGroup.of s) = Multiplicative.ofAdd s.val
  cardinality : generators.card + relators.card ≤ (k + 1) ^ cardinalExponent
  length : ∀ w ∈ relators, w.length ≤ lengthOffset + lengthSlope * Nat.clog 2 (k + 1)
  stable : ∀ (D : Type) [Fintype D] [DecidableEq D] [Nonempty D]
      (U : ↑generators → unitary (Matrix D D ℂ)),
    ∃ π : Multiplicative (Binary k) →* unitary (Matrix D D ℂ),
      (∑ s, normSq ((U s : Matrix D D ℂ) -
        (π (Multiplicative.ofAdd s.val) : Matrix D D ℂ))) / (generators.card : ℝ) ≤
        ∑ w ∈ relators, weight w *
          normSq ((eval (A := unitary (Matrix D D ℂ)) U w : Matrix D D ℂ) - 1)

set_option maxHeartbeats 1300000 in
-- Unfold the absolute base factor and route the clean construction through the coefficient-one endpoint.
theorem binary_stable_presentations :
    ∃ a b c : ℕ, ∀ k : ℕ, 0 < k → Nonempty (StablePresentation k a b c) := by
  let J := CVYBase.concreteBaseHeight
  let C₁ := CVYBase.concreteBaseConstant
  let a := 4 * ((6 * 862 + 2 * J + 2) + 1) + 4
  let K := scale C₁ 4
  let W := 4 * 4 * K
  refine ⟨a + 2 + (a + 4) * (24 * K), 2 + W * 3, W * a, ?_⟩
  intro k hk
  let _ : Fintype (BitField 3200 k) := Fintype.ofFinite _
  let _ : DecidableEq (BitField 3200 k) := Classical.decEq _
  let S := CVYBase.baseGenerators (CVYBase.concreteInitialVectors k) J
  have hJ : 1 ≤ J := by decide
  have hS : S.Nonempty := ⟨CVYBase.standard ⟨0, hk⟩, CVYBase.standard_mem_base _ hJ _⟩
  let _ : Nonempty ↑S := ⟨⟨hS.choose, hS.choose_spec⟩⟩
  let gen : ↑S ↪ Binary k := ⟨Subtype.val, Subtype.val_injective⟩
  have hgen (s : ↑S) : gen s ≠ 0 := by
    intro h
    exact CVYBase.zero_not_mem_base _ J (show (0 : Binary k) ∈ S from h ▸ s.property)
  have hC : 0 ≤ C₁ := by
    unfold C₁ CVYBase.concreteBaseConstant CVYBase.uniformExtensionConstant
      CVYBase.concreteBaseScale CVYBase.concreteBasisConstant cvyProbeConstant
      RevisedTensor.revisedConstant RevisedTensor.tableConstant
    positivity
  obtain ⟨rawId, hraw⟩ := CVYBase.clean_identification k hk J hJ
  obtain ⟨law, e, he, hcard, hlen⟩ := binary_from_bounded_length k hk gen hgen
    (CVYBase.concreteCleanWord k hk J) (CVYBase.concreteCleanWeight k hk J)
    (CVYBase.concreteCleanWeight_pos k hk J) (CVYBase.concreteCleanWeight_total k hk J)
    (CVYBase.clean_word_nonempty k hk J hJ) (CVYBase.clean_square_present k hk J)
    C₁ hC 4 (by decide) (CVYBase.clean_word_length k hk J)
    (CVYBase.concreteClean_baseBound k hk) a (CVYBase.concreteClean_poly k hk J hJ) rawId hraw
  refine ⟨⟨S, hS, CVYBase.zero_not_mem_base _ J, law.support, law.weight, law.full,
    law.total, e, he, ?_, ?_, ?_⟩⟩
  · rwa [Fintype.card_coe] at hcard
  · intro w hw
    have h := hlen w hw
    change w.length ≤ 2 + W * (3 + a * Nat.clog 2 (k + 1)) at h
    rwa [Nat.mul_add, ← Nat.mul_assoc, ← Nat.add_assoc] at h
  · intro D inst₁ inst₂ inst₃ U
    have h := law.coefficient_one D U
    rwa [Fintype.card_coe] at h

end Papers.LowTotalDegree.BCSHalting.CVYFullManuscript
