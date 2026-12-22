module

public import Papers.LowTotalDegree.ProjectionPCPShortFieldRejection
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
open ProjectionPCPShortRepairChain ProjectionPCPShortLaw
open ProjectionPCPFieldSampler ProjectionPCPFieldBitDraw ProjectionPCPFieldBitLaw
open ProjectionPCPFieldBitLawLinear ProjectionPCPFieldBitClauses
open ProjectionPCPShortFieldRecovery ProjectionPCPShortFieldClause ProjectionPCPShortFieldParity
open ProjectionPCPShortFieldRejection
open scoped BigOperators ComplexOrder

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra Bit F]
variable {m ℓ q s k : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable (basis : F ≃ₗ[Bit] (Fin k → Bit)) (C : Config F m ℓ q)
  (linRead : F →ₗ[Bit] Bit) (hs : 0 < s) (hRead : linRead 1 = 1) (sign : Fin ℓ → Fin 3 → Bool)

local notation "I" => (Width k : Name F m ℓ s → Type)
local notation "FieldStrategy" => (ProjectionPCPFirstLineDecode.Strategy F m ℓ s ι κ)

variable (S : ProjectionPCPShortStrategy.Strategy (Width k : Name F m ℓ s → Type) ι κ)
    (D : Decoded S)

def pairAtDraw (r : Draw F m ℓ s) : ℝ :=
  pair S.state (D.P (left C r)) (D.Q (left C r))

set_option maxHeartbeats 500000 in
-- Every concrete field draw is one of the exact curve-question forms.
theorem clause_le_at_draw (r : Draw F m ℓ s) :
    clauseFailure basis C linRead sign S D r ≤
      pairAtDraw C S D r + usualClauseBudget basis C linRead hs hRead sign S D r := by
  have hp (r) : 0 ≤ pairAtDraw C S D r :=
    prob_nonneg S.positive (D.P (left C r)) (D.Q (left C r)) _
  have zero_bad (r : Draw F m ℓ s)
      (h : ∀ a, ¬ clauseBad basis C linRead sign r a) :
      clauseFailure basis C linRead sign S D r = 0 := by
    unfold clauseFailure MixedBlock.prob
    simp only [h, ite_false, sum_const_zero]
  cases r with
  | line j l t =>
    rw [zero_bad (.line j l t) (fun _ => not_false)]
    exact (hp (.line j l t)).trans_eq (add_zero _).symm
  | inner j t w u =>
    cases j with
    | inl l =>
      rw [zero_bad (.inner (.inl l) t w u) (fun _ e => by change true = false at e; cases e)]
      exact (hp (.inner (.inl l) t w u)).trans_eq (add_zero _).symm
    | inr jw =>
      obtain ⟨j, r₀⟩ := jw
      let d : Draw F m ℓ s := .inner (.inr (j, r₀)) t w u
      have h := concrete_clause_le basis C linRead hs hRead sign S D j r₀ t
        (innerCurve C (.inr (j, r₀)) t w) (D.Q (right C d))
      dsimp only at h
      rw [add_assoc] at h
      exact h
  | outer j t w =>
    cases j with
    | inl l =>
      rw [zero_bad (.outer (.inl l) t w) (fun _ e => by change true = false at e; cases e)]
      exact (hp (.outer (.inl l) t w)).trans_eq (add_zero _).symm
    | inr jw =>
      obtain ⟨j, r₀⟩ := jw
      let d : Draw F m ℓ s := .outer (.inr (j, r₀)) t w
      have h := concrete_clause_le basis C linRead hs hRead sign S D j r₀ t
        (innerCurve C (.inr (j, r₀)) t w) (D.Q (right C d))
      dsimp only at h
      rw [add_assoc] at h
      exact h

end Papers.LowTotalDegree.ProjectionPCPShortFieldSoundness
