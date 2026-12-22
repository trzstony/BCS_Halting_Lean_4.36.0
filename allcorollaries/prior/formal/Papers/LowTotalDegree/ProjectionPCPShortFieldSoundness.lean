module

public import Papers.LowTotalDegree.ProjectionPCPShortFieldDrawBudget
public import Papers.LowTotalDegree.ProjectionPCPShortFieldTransfers
public import Papers.LowTotalDegree.ProjectionPCPShortFieldAverages
public import Papers.LowTotalDegree.ProjectionPCPErrorBudget
import Mathlib.Tactic

/-! Quantitative assembly of the three-bit reduction on the literal
field law. Both decoded measurements and the field strategy remain
on the original spaces and use the original mixed state. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPShortFieldSoundness

open Matrix Finset Cslib.Quantum
open BCSHalting BCSHalting.RecoveryPuncturedDesign BCSHalting.RecoveryDistance
open ProjectionPCPShortTables ProjectionPCPShortVerifier ProjectionPCPShortDecodedBudget
open ProjectionPCPShortStrategy ProjectionPCPShortTestedBudget ProjectionPCPShortSlots
open ProjectionPCPShortRepairChain ProjectionPCPShortFieldAverages ProjectionPCPShortLaw
open ProjectionPCPFieldSampler ProjectionPCPFieldBitDraw ProjectionPCPFieldBitLaw
open ProjectionPCPFieldBitLawLinear ProjectionPCPFieldBitClauses
open ProjectionPCPShortFieldRecovery ProjectionPCPShortFieldClause ProjectionPCPShortFieldParity
open ProjectionPCPShortFieldRejection ProjectionPCPShortFieldTransfers
open ProjectionPCPShortFieldConditioning
open scoped BigOperators ComplexOrder

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra Bit F]
variable {m ℓ q s k : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable (basis : F ≃ₗ[Bit] (Fin k → Bit)) (C : Config F m ℓ q)
  (linRead : F →ₗ[Bit] Bit) (hs : 0 < s) (hRead : linRead 1 = 1) (sign : Fin ℓ → Fin 3 → Bool)

local notation "I" => (Width k : Name F m ℓ s → Type)
local notation "FieldStrategy" => (ProjectionPCPFirstLineDecode.Strategy F m ℓ s ι κ)

variable (S : ProjectionPCPShortStrategy.Strategy (Width k : Name F m ℓ s → Type) ι κ)
    (D : Decoded S)

-- Each occurrence budget is transported through the actual hidden draw.
theorem recovered_field_loss (hm : 0 < m) (hℓ : 0 < ℓ) (hq : 4 < Fintype.card F)
    (hk : 2 ≤ k) :
    let e := endpoint (s := s) C hm hℓ hs hq
    let c := constraint C hm hℓ hs hq basis linRead hRead sign hk
    ProjectionPCPFieldRecovery.fieldLoss C (recovered basis S D) (readBit linRead) sign ≤
      10 ^ (5 : ℕ) * sharpBlockConstant 3 * shortLoss S e (occurrenceLaw c) c := by
  let e := endpoint (s := s) C hm hℓ hs hq
  let c := constraint C hm hℓ hs hq basis linRead hRead sign hk
  let o := occurrenceLaw c
  let ζ := shortLoss S e o c
  let K := sharpBlockConstant 3
  let B := 3 * (3 + 450 + 6) * K * ζ
  let f (r : Draw F m ℓ s) (c : Constraint I) (i : Fin c.kind.arity) := testerMatches S D ⟨c, i⟩
  have hf (r : Draw F m ℓ s) (c : Constraint I) (i : Fin c.kind.arity) : 0 ≤ f r c i :=
    prob_nonneg S.positive _ _ _
  have hName (w : Name F m ℓ s → ℝ) (hw : ∀ i, 0 ≤ w i) :
      o.average (fun r => w r.1) ≤ 2 * e.average w :=
    occurrence_name_le C hm hℓ hs hq basis linRead hRead sign hk w hw
  have hWidth (i : Name F m ℓ s) : 2 ≤ Fintype.card (Point (Width k i) Bit) := by
    have hc : Fintype.card (Point (Width k i) Bit) = Fintype.card (Width k i → Bit) - 1 := by
      simpa only [← Nat.card_eq_fintype_card] using (point_card («I» := Width k i) (F := Bit))
    rw [hc, Fintype.card_fun, ZMod.card]
    have hw := pow_le_pow_right₀ (show 1 ≤ (2 : ℕ) by decide) (width_card_ge hk i)
    omega
  have hB := tested_error_bound S D e c hWidth hName
  change occurrenceAverage basis C linRead hs hRead sign f ≤ B at hB
  have hClauseTest := clause_slots_le_twelve basis C linRead hs hRead sign f hf
  change average C (usualClauseBudget basis C linRead hs hRead sign S D) ≤
    12 * occurrenceAverage basis C linRead hs hRead sign f at hClauseTest
  have hParityTest := equality_slots_le_four basis C linRead hs hRead sign f hf
  have hEqSlots :
      designatedEquality basis C (ProjectionPCPShortFieldTransfers.slotSum f) =
        average C (fun r => 𝔼 v : Point (Width k (right C r)) Bit,
          equalitySlotError basis C S D r v) := by
    unfold designatedEquality equalityAverage
    apply congrArg (average C)
    funext r
    apply Finset.expect_congr rfl
    intro v _
    change (∑ x : Fin 2, testerMatches S D ⟨equalityConstraint basis C r v, x⟩) =
      testerMatches S D ⟨equalityConstraint basis C r v, (0 : Fin 2)⟩ +
        testerMatches S D ⟨equalityConstraint basis C r v, (1 : Fin 2)⟩
    rw [Fin.sum_univ_two]
  rw [hEqSlots] at hParityTest
  obtain ⟨hζ, hUniform, _, _⟩ := loss_bounds S e o c
  have hK : 1 ≤ K := by norm_num [K, sharpBlockConstant]
  have hPairRef := e.mono D.pair
  rw [Average.scale] at hPairRef
  change _ ≤ K * uniformBranch S e at hPairRef
  have hPair := left_endpoint_le C
    (fun _ i => pair S.state (D.P i) (D.Q i)) (fun _ i => prob_nonneg S.positive (D.P i) (D.Q i) _)
  change average C (pairAtDraw C S D) ≤
    2 * e.average (fun i => pair S.state (D.P i) (D.Q i)) at hPair
  have hPair' : average C (pairAtDraw C S D) ≤ 6 * K * ζ := by
    have hU := mul_le_mul_of_nonneg_left hUniform (zero_le_one.trans hK)
    linarith only [hPair, hPairRef, hU]
  have hClause := drawAverage_mono C (clause_le_at_draw basis C linRead hs hRead sign S D)
  rw [drawAverage_add] at hClause
  have hParity := drawAverage_mono C (parityFailure_le basis C S D · hk)
  change average C (parityFailure basis C S D) ≤ average C (fun r => 6 * (pairAtDraw C S D r +
    (𝔼 v : Point (Width k (right C r)) Bit, equalitySlotError basis C S D r v))) at hParity
  rw [drawAverage_scale, drawAverage_add] at hParity
  have hLoss := field_loss_le_parity_add_clause basis C linRead sign S D
  have hScalar := ProjectionPCPErrorBudget.field_answer_bit_budget hK hζ
  change ProjectionPCPFieldRecovery.fieldLoss C (recovered basis S D) (readBit linRead) sign ≤
    10 ^ (5 : ℕ) * K * ζ
  linarith only [hB, hClauseTest, hParityTest, hPair', hClause, hParity, hLoss, hScalar]

end Papers.LowTotalDegree.ProjectionPCPShortFieldSoundness
