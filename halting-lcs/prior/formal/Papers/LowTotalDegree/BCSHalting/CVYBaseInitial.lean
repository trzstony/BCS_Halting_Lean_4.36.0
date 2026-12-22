module

public import Papers.LowTotalDegree.BCSHalting.CVYBaseLabels
public import Papers.LowTotalDegree.BCSHalting.CVYBitResources
import Mathlib.Tactic

/-! Exact distinct nonzero comparison labels and their uniform polynomial
size bound before adding any fixed-weight slices. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYBase

open Finset CVY
open scoped BigOperators

variable (k : ℕ) [Fintype (BitField 3200 k)] [DecidableEq (BitField 3200 k)]

local notation "F₀" => BitField 3200 k
local notation "M₀" => bitOuterDim k
local notation "S₀" => bitInnerDim k

abbrev AliceMaskIndex := AliceQuestion F₀ k M₀ S₀ × Bits (AliceIndex k)
abbrev BobFieldMaskIndex := BobFieldQuestion F₀ k M₀ S₀ × Bits (BobFieldIndex k)
abbrev BobBitMaskIndex := Fin k × Bits Unit

abbrev InitialMaskIndex := AliceMaskIndex k ⊕ BobFieldMaskIndex k ⊕ BobBitMaskIndex k

def concreteInitialLabel : InitialMaskIndex k → Binary k
  | .inl (a, t) => pulledMask (linearAlice k a) t
  | .inr (.inl (b, t)) => pulledMask (linearBobField k b) t
  | .inr (.inr (i, t)) => pulledMask (linearBobBit k i) t

/-- Deduplicate all labels across both parties, and omit the identity. -/
def concreteInitialVectors : Finset (Binary k) :=
  ((univ : Finset (InitialMaskIndex k)).image (concreteInitialLabel k)).erase 0

theorem concreteInitialLabel_mem (x : InitialMaskIndex k) (h : concreteInitialLabel k x ≠ 0) :
    concreteInitialLabel k x ∈ concreteInitialVectors k :=
  mem_erase.mpr ⟨h, mem_image.mpr ⟨x, mem_univ _, rfl⟩⟩

theorem concreteInitialVectors_basis (i : Fin k) : standard i ∈ concreteInitialVectors k := by
  have he : concreteInitialLabel k (.inr (.inr (i, fun _ => 1))) = standard i :=
    linearBobBit_mask k i
  rw [← he]
  apply concreteInitialLabel_mem
  rw [he]
  exact standard_ne_zero i

theorem concreteInitialLabels_count :
    (concreteInitialVectors k).card ≤ Fintype.card (InitialMaskIndex k) := by
  unfold concreteInitialVectors
  exact (card_erase_le).trans (card_image_le.trans (by rw [card_univ]))

local notation "N₀" => 2 * bitPaddedCount k

set_option exponentiation.threshold 2048 in
/-- This degree is independent of the later parameter J and of the
matrix dimension. -/
theorem concreteInitialLabels_polynomial : (concreteInitialVectors k).card ≤ N₀ ^ 862 := by
  have hN : 2 ≤ N₀ := by
    have : 16 ≤ bitPaddedCount k := le_max_left ..
    omega
  have hpN : 0 < N₀ := by omega
  have hk : k ≤ N₀ := by
    have : k ≤ bitPaddedCount k := le_max_right ..
    omega
  obtain ⟨ha, hb, _⟩ := concreteBit_cardinality_polynomial k
  obtain ⟨_, hcoeff⟩ := cvyQueryPointCounts k
  have hq : Fintype.card F₀ ≤ N₀ ^ 264 := by
    have hh : 0 < Fintype.card F₀ := Fintype.card_pos
    apply le_trans _ hcoeff
    simpa only [pow_one] using Nat.pow_le_pow_right hh (Nat.le_add_left 1 S₀)
  have hco : Fintype.card (Bits (AliceIndex k)) ≤ N₀ ^ 264 := by
    rw [← Fintype.card_congr (coeffCoordinates (F := F₀) S₀).toEquiv]
    change Fintype.card (Fin (S₀ + 1) → F₀) ≤ _
    rw [Fintype.card_fun, Fintype.card_fin]
    exact hcoeff
  have hbo : Fintype.card (Bits (BobFieldIndex k)) ≤ N₀ ^ 264 := by
    rwa [← Fintype.card_congr (fieldCoordinates (F := F₀)).toEquiv]
  have hf : Fintype.card (BobFieldQuestion F₀ k M₀ S₀) ≤ N₀ ^ 333 :=
    (Fintype.card_le_of_injective Sum.inl (Sum.inl_injective :
      Function.Injective (Sum.inl : BobFieldQuestion F₀ k M₀ S₀ → BobQuestion F₀ k M₀ S₀))).trans hb
  have ha' : Fintype.card (AliceMaskIndex k) ≤ N₀ ^ 860 := by
    rw [Fintype.card_prod]
    exact (Nat.mul_le_mul ha hco).trans_eq (pow_add N₀ 596 264).symm
  have hb' : Fintype.card (BobFieldMaskIndex k) ≤ N₀ ^ 597 := by
    rw [Fintype.card_prod]
    exact (Nat.mul_le_mul hf hbo).trans_eq (pow_add N₀ 333 264).symm
  have ht : Fintype.card (BobBitMaskIndex k) ≤ N₀ ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_fin,
      ← Fintype.card_congr bitCoordinates.toEquiv, ZMod.card, pow_two]
    exact Nat.mul_le_mul hk hN
  refine (concreteInitialLabels_count k).trans ?_
  change Fintype.card (AliceMaskIndex k ⊕ (BobFieldMaskIndex k ⊕ BobBitMaskIndex k)) ≤ _
  rw [Fintype.card_sum, Fintype.card_sum]
  have hleft : Fintype.card (BobFieldMaskIndex k) + Fintype.card (BobBitMaskIndex k) ≤
      N₀ ^ 861 := by
    grw [hb', ht, Nat.pow_le_pow_right hpN (by decide : 597 ≤ 860),
      Nat.pow_le_pow_right hpN (by decide : 2 ≤ 860)]
    rw [pow_succ]
    nlinarith
  grw [ha', hleft, Nat.pow_le_pow_right hpN (by decide : 860 ≤ 861)]
  rw [pow_succ]
  nlinarith

end Papers.LowTotalDegree.BCSHalting.CVYBase
