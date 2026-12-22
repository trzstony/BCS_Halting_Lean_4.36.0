module

public import Papers.LowTotalDegree.BCSHalting.CVYBitGrowth
import Mathlib.Tactic

/-! Concrete polynomial bounds for the finite CVY sampler and logarithmic
bounds for every answer space. No hidden dimension or game parameter enters
the exponents. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.CVY

private theorem pow_sum_le_next (N a c d : ℕ) (hN : 2 ≤ N) (ha : a ≤ d) (hc : c ≤ d) :
    N ^ a + N ^ c ≤ N ^ (d + 1) := by
  have hpos : 0 < N := by omega
  calc
    _ ≤ N ^ d + N ^ d :=
      Nat.add_le_add (Nat.pow_le_pow_right hpos ha) (Nat.pow_le_pow_right hpos hc)
    _ = 2 * N ^ d := by ring
    _ ≤ _ := by rw [pow_succ']; exact Nat.mul_le_mul_right _ hN

theorem cvyTwoPowGridSide_le (k : ℕ) : 2 ^ bitGridSide k ≤ 2 * bitPaddedCount k := by
  have h := bitGridSide_ge_four k
  have hs : 0 < bitGridSide k := by omega
  have hp : 2 ^ (bitGridSide k).pred < bitPaddedCount k :=
    Nat.pow_pred_clog_lt_self 2 (lt_of_lt_of_le (by decide : 1 < 16) (le_max_left 16 k))
  calc
    _ = 2 ^ ((bitGridSide k).pred + 1) :=
      congrArg (fun n : ℕ => 2 ^ n) (Nat.succ_pred_eq_of_pos hs).symm
    _ ≤ _ := by rw [pow_succ']; exact Nat.mul_le_mul_left _ hp.le

theorem cvyAlice_answerBits_le (k : ℕ) :
    Module.finrank Bit (Coefficients (BitField 3200 k) (bitInnerDim k)) ≤ 264 * bitGridSide k := by
  rw [concreteBitAlice_finrank]
  exact (cvyBit_log_products k).2

section QueryCounts

variable (k : ℕ) [Fintype (BitField 3200 k)] [DecidableEq (BitField 3200 k)]

local notation "F₀" => BitField 3200 k
local notation "m₀" => bitOuterDim k
local notation "s₀" => bitInnerDim k
local notation "q₀" => Fintype.card F₀
local notation "L₀(" n ")" => Fintype.card (LocalVerifierSampler.Line F₀ n)
local notation "J₀" => Fintype.card (OuterQuestion F₀ k m₀)
local notation "A₀" => Fintype.card (AliceQuestion F₀ k m₀ s₀)
local notation "B₀" => Fintype.card (BobFieldQuestion F₀ k m₀ s₀)
local notation "N₀" => 2 * bitPaddedCount k

omit [DecidableEq F₀] in
set_option exponentiation.threshold 2048 in
theorem cvyQueryPointCounts : q₀ ^ m₀ ≤ N₀ ^ 33 ∧ q₀ ^ (s₀ + 1) ≤ N₀ ^ 264 := by
  have hq : q₀ = 2 ^ bitFieldExponent 3200 k := by
    rw [← Nat.card_eq_fintype_card, bitField_card]
  have hh := cvyTwoPowGridSide_le k
  obtain ⟨hm, hs⟩ := cvyBit_log_products k
  rw [hq, ← pow_mul, ← pow_mul]
  constructor
  · calc
      _ ≤ 2 ^ (bitGridSide k * 33) := by
        apply Nat.pow_le_pow_right (by decide : 0 < 2)
        rw [mul_comm _ (bitOuterDim k), mul_comm _ 33]
        exact hm
      _ ≤ _ := by
        have hpow := Nat.pow_le_pow_left hh 33
        rwa [← pow_mul] at hpow
  · calc
      _ ≤ 2 ^ (bitGridSide k * 264) := by
        apply Nat.pow_le_pow_right (by decide : 0 < 2)
        rw [mul_comm _ (bitInnerDim k + 1), mul_comm _ 264]
        exact hs
      _ ≤ _ := by
        have hpow := Nat.pow_le_pow_left hh 264
        rwa [← pow_mul] at hpow

set_option exponentiation.threshold 2048 in
/-- Upper bounds for the number of Alice questions, Bob questions, and
raw tests respectively. The number of support tests is at most the last
finite cardinality. -/
theorem concreteBit_cardinality_polynomial :
    A₀ ≤ N₀ ^ 596 ∧ Fintype.card (BobQuestion F₀ k m₀ s₀) ≤ N₀ ^ 333 ∧
      Fintype.card (BitTest F₀ k m₀ s₀) ≤ N₀ ^ 1193 := by
  have hN : 2 ≤ N₀ := by
    have : 16 ≤ bitPaddedCount k := le_max_left ..
    omega
  have hpN : 0 < N₀ := by omega
  have hk : k ≤ N₀ ^ 1 := by
    rw [pow_one]
    have : k ≤ bitPaddedCount k := le_max_right ..
    omega
  have hq : 0 < q₀ := Fintype.card_pos
  obtain ⟨hpm, hps⟩ := cvyQueryPointCounts k
  have hps' : q₀ ^ s₀ ≤ N₀ ^ 264 := (Nat.pow_le_pow_right hq (Nat.le_succ _)).trans hps
  have hq' : q₀ ≤ N₀ ^ 264 := by
    have h₁ : q₀ ^ 1 ≤ q₀ ^ (s₀ + 1) := Nat.pow_le_pow_right hq (by omega)
    rw [pow_one] at h₁
    exact h₁.trans hps
  have hlm : L₀(m₀) ≤ N₀ ^ 66 := by
    refine (bitLineCount_le m₀).trans ?_
    rw [two_mul, pow_add]
    exact (Nat.mul_le_mul hpm hpm).trans_eq (by rw [← pow_add])
  have hls : L₀(s₀) ≤ N₀ ^ 528 := by
    refine (bitLineCount_le s₀).trans ?_
    rw [two_mul, pow_add]
    exact (Nat.mul_le_mul hps' hps').trans_eq (by rw [← pow_add])
  have hj : J₀ ≤ N₀ ^ 67 := by
    rw [bitOuterQuestion_card]
    calc
      _ ≤ N₀ ^ 66 + N₀ ^ 34 :=
        Nat.add_le_add hlm ((Nat.mul_le_mul hk hpm).trans_eq (by rw [← pow_add]))
      _ ≤ _ := pow_sum_le_next N₀ 66 34 66 hN (by decide) (by decide)
  have ha : A₀ ≤ N₀ ^ 596 := by
    rw [bitAliceQuestion_card]
    have hsums : L₀(s₀) + q₀ ^ (s₀ + 1) ≤ N₀ ^ 529 :=
      (Nat.add_le_add hls hps).trans (pow_sum_le_next N₀ 528 264 528 hN (by decide) (by decide))
    exact (Nat.mul_le_mul hj hsums).trans_eq (pow_add N₀ 67 529).symm
  have hb : B₀ ≤ N₀ ^ 332 := by
    rw [bitBobFieldQuestion_card]
    calc
      _ ≤ N₀ ^ 331 + N₀ ^ 33 :=
        Nat.add_le_add ((Nat.mul_le_mul hj hps').trans_eq (by rw [← pow_add])) hpm
      _ ≤ _ := pow_sum_le_next N₀ 331 33 331 hN (by decide) (by decide)
  refine ⟨ha, ?_, ?_⟩
  · rw [bitBobQuestion_card]
    exact (Nat.add_le_add hb hk).trans
      (pow_sum_le_next N₀ 332 1 332 hN (by decide) (by decide))
  · rw [bitTest_card]
    have hx : B₀ * q₀ + k ≤ N₀ ^ 597 := by
      calc
        _ ≤ N₀ ^ 596 + N₀ ^ 1 :=
          Nat.add_le_add ((Nat.mul_le_mul hb hq').trans_eq (by rw [← pow_add])) hk
        _ ≤ _ := pow_sum_le_next N₀ 596 1 596 hN (by decide) (by decide)
    exact (Nat.mul_le_mul ha hx).trans_eq (pow_add N₀ 596 597).symm

end QueryCounts

end Papers.LowTotalDegree.BCSHalting.CVY
