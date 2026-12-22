module

public import Papers.LowTotalDegree.BCSHalting.HaltingLCSWeightedBitConcrete
import Mathlib.Tactic

/-! Finite cardinality bounds at the exact field threshold of Halting-LCS.
No assertion about executable enumeration is made by these cardinal bounds. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVY.Weighted

private theorem pow_sum_le_next (N a c d : ℕ) (hN : 2 ≤ N) (ha : a ≤ d) (hc : c ≤ d) :
    N ^ a + N ^ c ≤ N ^ (d + 1) := by
  have hpos : 0 < N := by omega
  calc
    _ ≤ N ^ d + N ^ d :=
      Nat.add_le_add (Nat.pow_le_pow_right hpos ha) (Nat.pow_le_pow_right hpos hc)
    _ = 2 * N ^ d := by ring
    _ ≤ _ := by rw [pow_succ']; exact Nat.mul_le_mul_right _ hN

section QueryCounts

variable (k : ℕ) [Fintype (ManuscriptField k)] [DecidableEq (ManuscriptField k)]

local notation "F₀" => ManuscriptField k
local notation "m₀" => bitOuterDim k
local notation "s₀" => bitInnerDim k
local notation "q₀" => Fintype.card F₀
local notation "L₀(" n ")" => Fintype.card (LocalVerifierSampler.Line F₀ n)
local notation "J₀" => Fintype.card (OuterQuestion F₀ k m₀)
local notation "A₀" => Fintype.card (AliceQuestion F₀ k m₀ s₀)
local notation "B₀" => Fintype.card (BobFieldQuestion F₀ k m₀ s₀)
local notation "N₀" => 2 * bitPaddedCount k

omit [DecidableEq F₀] in
set_option exponentiation.threshold 4096 in
theorem manuscriptPointCounts : q₀ ^ m₀ ≤ N₀ ^ 99 ∧ q₀ ^ (s₀ + 1) ≤ N₀ ^ 792 := by
  have hq : q₀ = 2 ^ bitFieldExponent (manuscriptFactor k) k := by
    rw [← Nat.card_eq_fintype_card, bitField_card]
  have hh := cvyTwoPowGridSide_le k
  obtain ⟨hm, hs⟩ := manuscript_log_products k
  rw [hq, ← pow_mul, ← pow_mul]
  constructor
  · calc
      _ ≤ 2 ^ (bitGridSide k * 99) := by
        apply Nat.pow_le_pow_right (by decide : 0 < 2)
        rw [mul_comm _ (bitOuterDim k), mul_comm _ 99]
        exact hm
      _ ≤ _ := by
        have hpow := Nat.pow_le_pow_left hh 99
        rwa [← pow_mul] at hpow
  · calc
      _ ≤ 2 ^ (bitGridSide k * 792) := by
        apply Nat.pow_le_pow_right (by decide : 0 < 2)
        rw [mul_comm _ (bitInnerDim k + 1), mul_comm _ 792]
        exact hs
      _ ≤ _ := by
        have hpow := Nat.pow_le_pow_left hh 792
        rwa [← pow_mul] at hpow

set_option exponentiation.threshold 4096 in
/-- Upper bounds for the number of Alice questions, Bob questions, and
raw tests respectively. The number of support tests is at most the last
finite cardinality. -/
theorem concrete_cardinality_polynomial :
    A₀ ≤ N₀ ^ 1784 ∧ Fintype.card (BobQuestion F₀ k m₀ s₀) ≤ N₀ ^ 993 ∧
      Fintype.card (BitTest F₀ k m₀ s₀) ≤ N₀ ^ 3569 := by
  have hN : 2 ≤ N₀ := by
    have : 16 ≤ bitPaddedCount k := le_max_left ..
    omega
  have hpN : 0 < N₀ := by omega
  have hk : k ≤ N₀ ^ 1 := by
    rw [pow_one]
    have : k ≤ bitPaddedCount k := le_max_right ..
    omega
  have hq : 0 < q₀ := Fintype.card_pos
  obtain ⟨hpm, hps⟩ := manuscriptPointCounts k
  have hps' : q₀ ^ s₀ ≤ N₀ ^ 792 := (Nat.pow_le_pow_right hq (Nat.le_succ _)).trans hps
  have hq' : q₀ ≤ N₀ ^ 792 := by
    have h₁ : q₀ ^ 1 ≤ q₀ ^ (s₀ + 1) := Nat.pow_le_pow_right hq (by omega)
    rw [pow_one] at h₁
    exact h₁.trans hps
  have hlm : L₀(m₀) ≤ N₀ ^ 198 := by
    refine (bitLineCount_le m₀).trans ?_
    rw [two_mul, pow_add]
    exact (Nat.mul_le_mul hpm hpm).trans_eq (by rw [← pow_add])
  have hls : L₀(s₀) ≤ N₀ ^ 1584 := by
    refine (bitLineCount_le s₀).trans ?_
    rw [two_mul, pow_add]
    exact (Nat.mul_le_mul hps' hps').trans_eq (by rw [← pow_add])
  have hj : J₀ ≤ N₀ ^ 199 := by
    rw [bitOuterQuestion_card]
    calc
      _ ≤ N₀ ^ 198 + N₀ ^ 100 :=
        Nat.add_le_add hlm ((Nat.mul_le_mul hk hpm).trans_eq (by rw [← pow_add]))
      _ ≤ _ := pow_sum_le_next N₀ 198 100 198 hN (by decide) (by decide)
  have ha : A₀ ≤ N₀ ^ 1784 := by
    rw [bitAliceQuestion_card]
    have hsums : L₀(s₀) + q₀ ^ (s₀ + 1) ≤ N₀ ^ 1585 :=
      (Nat.add_le_add hls hps).trans (pow_sum_le_next N₀ 1584 792 1584 hN (by decide) (by decide))
    exact (Nat.mul_le_mul hj hsums).trans_eq (pow_add N₀ 199 1585).symm
  have hb : B₀ ≤ N₀ ^ 992 := by
    rw [bitBobFieldQuestion_card]
    calc
      _ ≤ N₀ ^ 991 + N₀ ^ 99 :=
        Nat.add_le_add ((Nat.mul_le_mul hj hps').trans_eq (by rw [← pow_add])) hpm
      _ ≤ _ := pow_sum_le_next N₀ 991 99 991 hN (by decide) (by decide)
  refine ⟨ha, ?_, ?_⟩
  · rw [bitBobQuestion_card]
    exact (Nat.add_le_add hb hk).trans
      (pow_sum_le_next N₀ 992 1 992 hN (by decide) (by decide))
  · rw [bitTest_card]
    have hx : B₀ * q₀ + k ≤ N₀ ^ 1785 := by
      calc
        _ ≤ N₀ ^ 1784 + N₀ ^ 1 :=
          Nat.add_le_add ((Nat.mul_le_mul hb hq').trans_eq (by rw [← pow_add])) hk
        _ ≤ _ := pow_sum_le_next N₀ 1784 1 1784 hN (by decide) (by decide)
    exact (Nat.mul_le_mul ha hx).trans_eq (pow_add N₀ 1784 1785).symm

end QueryCounts

end Papers.LowTotalDegree.BCSHalting.CVY.Weighted
