module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitTicketDenominators
import Mathlib.Tactic

/-! Each positive short-game coin lies over a positive field draw. This
rearranges all three hidden branches by that draw without identifying
even coins that produce the same visible ticket. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPShortNativeIndexSum

open Finset ProjectionPCPFieldSampler ProjectionPCPFieldBitDraw
open ProjectionPCPFieldBitGameCoins ProjectionPCPFieldBitCoinMass
open ProjectionPCPFieldBitDrawMass ProjectionPCPFieldBitExplicitGame
open ProjectionPCPShortTables ProjectionPCPShortVerifier ProjectionPCPExplicitProjection
open ProjectionPCPShortOccurrence
open BCSHalting RecoveryPuncturedDesign
open scoped BigOperators

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra Bit F] {m ℓ q s k : ℕ}
variable (basis : F ≃ₗ[Bit] (Fin k → Bit)) (C : Config F m ℓ q)
  (read : F →ₗ[Bit] Bit) (hs : 0 < s) (hRead : read 1 = 1) (sign : Fin ℓ → Fin 3 → Bool)

local notation "S" => ShortCoin basis C read hs hRead sign
local notation "Draw" => ProjectionPCPFieldBitDraw.Draw F m ℓ s
local notation "Mass" => shortMass basis C read hs hRead sign
local notation "Occ" => OccurrenceCoin basis C read hs hRead sign

def fieldDraw : S → Draw
  | .inl a => a.1
  | .inr (.inl a) => a.1.1.1
  | .inr (.inr a) => a.1.1

set_option maxHeartbeats 650000 in
-- Cardinality witnesses are the actual choices carried by the dependent coin.
theorem coin_pos_iff (a : S) :
    0 < Mass a ↔ 0 < drawMass C (fieldDraw basis C read hs hRead sign a) := by
  have cardPos {α : Type} [Fintype α] (x : α) : (0 : ℚ) < Fintype.card α :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
  rcases a with a | a | a
  · simp only [shortMass, fieldDraw, div_pos_iff_of_pos_right (cardPos a.2.2.1),
      div_pos_iff_of_pos_right (show (0 : ℚ) < 2 by norm_num),
      div_pos_iff_of_pos_right (show (0 : ℚ) < 3 by norm_num)]
  · have hn : (0 : ℚ) < (coinRow basis C read hs hRead sign a.1.1).kind.arity :=
      Nat.cast_pos.mpr (Nat.zero_lt_of_lt a.1.2.isLt)
    simp only [shortMass, fieldDraw, occurrenceMass, coinMass,
      div_pos_iff_of_pos_right (cardPos a.2.1), div_pos_iff_of_pos_right (cardPos a.1.1.2.1),
      div_pos_iff_of_pos_right hn, div_pos_iff_of_pos_right (show (0 : ℚ) < 3 by norm_num),
      div_pos_iff_of_pos_right (show (0 : ℚ) < 4 by norm_num)]
  · have hn : (0 : ℚ) < (coinRow basis C read hs hRead sign a.1).kind.arity :=
      Nat.cast_pos.mpr (Nat.zero_lt_of_lt a.2.isLt)
    simp only [shortMass, fieldDraw, occurrenceMass, coinMass,
      div_pos_iff_of_pos_right (cardPos a.1.2.1), div_pos_iff_of_pos_right hn,
      div_pos_iff_of_pos_right (show (0 : ℚ) < 3 by norm_num),
      div_pos_iff_of_pos_right (show (0 : ℚ) < 4 by norm_num)]

def underUniform (f : S → ℕ) (r : Draw) : ℕ :=
  ∑ i : Fin 2, ∑ p : OrderedPair (Width k (endpoint C r i)) Bit, ∑ a : Fin 3,
    f (.inl ⟨r, i, p, a⟩)

def underTested (f : S → ℕ) (c : Coin C s k) : ℕ :=
  ∑ a : Fin (coinRow basis C read hs hRead sign c).kind.arity,
    f (.inr (.inr ⟨c, a⟩))

def underRepair (f : S → ℕ) (c : Coin C s k) : ℕ :=
  ∑ a : Fin (coinRow basis C read hs hRead sign c).kind.arity,
    ∑ t : Partner (observedOccurrence basis C read hs hRead sign ⟨c, a⟩).2, ∑ j : Fin 3,
      f (.inr (.inl ⟨⟨c, a⟩, t, j⟩))

def underDraw (f : S → ℕ) (r : Draw) : ℕ :=
  underUniform basis C read hs hRead sign f r +
    ∑ v : Point (Width k (right C r)) Bit, ∑ j : Fin 4,
      (underTested basis C read hs hRead sign f ⟨r, v, j⟩ +
        underRepair basis C read hs hRead sign f ⟨r, v, j⟩)

private def guard (p : Prop) (n : ℕ) : ℕ := by classical exact if p then n else 0

private theorem guard_eq (p : Prop) [Decidable p] (n : ℕ) :
    (if p then n else 0) = guard p n := by
  by_cases h : p <;> simp [guard, h]

private theorem guard_add (p : Prop) (a b : ℕ) :
    guard p (a + b) = guard p a + guard p b := by
  classical
  by_cases h : p <;> simp [guard, h]

private theorem sum_guard {I : Type} [Fintype I] (p : Prop) (f : I → ℕ) :
    (∑ i, guard p (f i)) = guard p (∑ i, f i) := by
  classical
  by_cases h : p <;> simp [guard, h]

set_option maxHeartbeats 900000 in
-- The nested dependent fibre retains the original constraint and occurrence indices.
theorem sum_live_rearrange (f : S → ℕ) :
    (∑ a : ActualDraw basis C read hs hRead sign, f a.val) =
      ∑ r ∈ univ.filter (fun r : Draw => 0 < drawMass C r),
        underDraw basis C read hs hRead sign f r := by
  classical
  rw [← Finset.sum_subtype (positiveMassSet Mass) (fun _ => Iff.rfl)]
  simp only [positiveMassSet, Finset.sum_filter, guard_eq, coin_pos_iff]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [fieldDraw, Fintype.sum_sigma, Fintype.sum_prod_type]
  simp only [sum_guard]
  simp only [underDraw, underUniform, underTested, underRepair, Finset.sum_add_distrib, guard_add]
  ac_rfl

end Papers.LowTotalDegree.ProjectionPCPShortNativeIndexSum
