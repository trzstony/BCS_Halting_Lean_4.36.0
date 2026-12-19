module

public import Papers.LowTotalDegree.ProjectionPCPShortFieldClause
public import Papers.LowTotalDegree.ProjectionPCPShortFieldRecoveryExact
public import Papers.LowTotalDegree.ProjectionPCPShortFieldParity
public import Papers.LowTotalDegree.ProjectionPCPFieldBitLawLinear
import Mathlib.Tactic

/-! Split the recovered field verifier's actual rejection into its
evaluation and clause obstructions. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPShortFieldRejection

open Matrix Cslib.Quantum
open BCSHalting BCSHalting.RecoveryPuncturedDesign BCSHalting.RecoveryDistance
open ProjectionPCPShortTables ProjectionPCPShortVerifier ProjectionPCPShortDecodedBudget
open ProjectionPCPShortWordReadout
open ProjectionPCPFieldSampler ProjectionPCPFieldBitDraw ProjectionPCPFieldBitLawLinear
open ProjectionPCPFieldBitClauses ProjectionPCPFieldBitCorrectness
open ProjectionPCPShortFieldRecovery ProjectionPCPShortFieldClause ProjectionPCPShortFieldParity
open scoped BigOperators ComplexOrder

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra Bit F]
variable {m ℓ q s k : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable (basis : F ≃ₗ[Bit] (Fin k → Bit)) (C : Config F m ℓ q)
  (linRead : F →ₗ[Bit] Bit) (sign : Fin ℓ → Fin 3 → Bool)

local notation "I" => (Width k : Name F m ℓ s → Type)

theorem reject_split (r : Draw F m ℓ s) (a : Point (I (left C r)) Bit → Bit)
    (b : Point (I (right C r)) Bit → Bit) :
    decodedAccept basis C (readBit linRead) sign r a b = false →
      evalMap basis C r (read a) ≠ read b ∨ clauseBad basis C linRead sign r a := by
  intro h
  by_contra! hGood
  have hTrue : decodedAccept basis C (readBit linRead) sign r a b = true := by
    cases r with
    | line j l t =>
      exact (lineAccept_iff_bitRelation basis C j l t (read a) (read b)).2 hGood.1.symm
    | inner j t w u =>
      apply (innerAccept_iff_bitRelation basis C (readBit linRead) sign j t w u (read a) (read b)).2
      exact ⟨hGood.1.symm, Bool.eq_true_of_not_eq_false hGood.2⟩
    | outer j t w =>
      apply (outerAccept_iff_bitRelation basis C (readBit linRead) sign j t w (read a) (read b)).2
      exact ⟨hGood.1.symm, Bool.eq_true_of_not_eq_false hGood.2⟩
  exact Bool.false_ne_true (h.symm.trans hTrue)

variable (S : ProjectionPCPShortStrategy.Strategy (Width k : Name F m ℓ s → Type) ι κ)
    (D : Decoded S)

theorem field_loss_le_parity_add_clause :
    ProjectionPCPFieldRecovery.fieldLoss C (recovered basis S D) (readBit linRead) sign ≤
      average C (parityFailure basis C S D) +
        average C (clauseFailure basis C linRead sign S D) := by
  rw [field_loss_exact, ← drawAverage_add]
  apply drawAverage_mono C
  intro r
  exact prob_union_le S.positive (D.P (left C r)) (D.Q (right C r))
    (fun a b h => reject_split basis C linRead sign r a b h)

end Papers.LowTotalDegree.ProjectionPCPShortFieldRejection
