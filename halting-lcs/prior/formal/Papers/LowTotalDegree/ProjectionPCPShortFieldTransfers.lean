module

public import Papers.LowTotalDegree.ProjectionPCPShortFieldConditioning
import Mathlib.Tactic

/-! Translate the actual mixed constraint-slot law into the exact two
conditional sums required by the field-answer argument. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPShortFieldTransfers

open Finset ProjectionPCPFieldSampler ProjectionPCPFieldBitDraw
open ProjectionPCPFieldBitLaw ProjectionPCPFieldBitLawLinear
open ProjectionPCPShortTables ProjectionPCPShortVerifier
open ProjectionPCPShortFieldConditioning
open BCSHalting.RecoveryPuncturedDesign
open scoped BigOperators

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra Bit F]
variable {m ℓ q s k : ℕ}
variable (basis : F ≃ₗ[Bit] (Fin k → Bit)) (C : Config F m ℓ q)
  (read : F →ₗ[Bit] Bit) (hs : 0 < s) (hRead : read 1 = 1) (sign : Fin ℓ → Fin 3 → Bool)

local notation "Row" => Constraint (Width k : Name F m ℓ s → Type)

def slotMean (f : Draw F m ℓ s → ∀ c : Row, Fin c.kind.arity → ℝ)
    (r : Draw F m ℓ s) (c : Row) : ℝ := 𝔼 i, f r c i

def slotSum (f : Draw F m ℓ s → ∀ c : Row, Fin c.kind.arity → ℝ)
    (r : Draw F m ℓ s) (c : Row) : ℝ := ∑ i, f r c i

omit [Algebra Bit F] in
private theorem slotSum_le_three (f : Draw F m ℓ s → ∀ c : Row, Fin c.kind.arity → ℝ)
    (hf : ∀ r c i, 0 ≤ f r c i)
    (r : Draw F m ℓ s) (c : Row) : slotSum f r c ≤ 3 * slotMean f r c := by
  unfold slotSum slotMean
  rw [← Fintype.card_mul_expect]
  apply mul_le_mul_of_nonneg_right
  · simp only [Fintype.card_fin]
    cases c.kind <;> norm_num
  · rw [Fintype.expect_eq_sum_div_card]
    exact div_nonneg (sum_nonneg fun i _ => hf r c i) (Nat.cast_nonneg _)

theorem clause_slots_le_twelve (f : Draw F m ℓ s → ∀ c : Row, Fin c.kind.arity → ℝ)
    (hf : ∀ r c i, 0 ≤ f r c i) :
    clauseSum basis C read hs hRead sign (slotSum f) ≤
      12 * occurrenceAverage basis C read hs hRead sign f := by
  let g := slotMean f
  have h := clauseSum_le basis C read hs hRead sign g (by
    intro r c
    dsimp only [g, slotMean]
    rw [Fintype.expect_eq_sum_div_card]
    exact div_nonneg (sum_nonneg fun i _ => hf r c i) (Nat.cast_nonneg _))
  have h₁ : clauseSum basis C read hs hRead sign (slotSum f) ≤
      3 * clauseSum basis C read hs hRead sign g := by
    unfold clauseSum
    rw [← drawAverage_scale]
    apply drawAverage_mono C
    intro r
    cases hc : clausePair basis C read hs hRead sign r with
    | none => simp
    | some p =>
      obtain ⟨p, z⟩ := p
      linarith only [slotSum_le_three f hf r p, slotSum_le_three f hf r z]
  change clauseSum basis C read hs hRead sign g ≤
    4 * occurrenceAverage basis C read hs hRead sign f at h
  linarith only [h₁, h]

theorem equality_slots_le_four (f : Draw F m ℓ s → ∀ c : Row, Fin c.kind.arity → ℝ)
    (hf : ∀ r c i, 0 ≤ f r c i) :
    designatedEquality basis C (slotSum f) ≤
      4 * occurrenceAverage basis C read hs hRead sign f := by
  let g := slotMean f
  have h := designatedEquality_le basis C read hs hRead sign g (by
    intro r c
    dsimp only [g, slotMean]
    rw [Fintype.expect_eq_sum_div_card]
    exact div_nonneg (sum_nonneg fun i _ => hf r c i) (Nat.cast_nonneg _))
  have h₁ : designatedEquality basis C (slotSum f) =
      2 * designatedEquality basis C g := by
    unfold designatedEquality
    rw [← drawAverage_scale]
    apply congrArg (average C)
    funext r
    unfold equalityAverage
    rw [mul_expect]
    apply Finset.expect_congr rfl
    intro v _
    unfold slotSum g slotMean
    rw [← Fintype.card_mul_expect]
    rfl
  change designatedEquality basis C g ≤ 2 * occurrenceAverage basis C read hs hRead sign f at h
  linarith only [h₁, h]

end Papers.LowTotalDegree.ProjectionPCPShortFieldTransfers
