module

public import Papers.LowTotalDegree.ProjectionPCPShortFieldRecovery
public import Papers.LowTotalDegree.ProjectionPCPShortParityTransfer
public import Papers.LowTotalDegree.ProjectionPCPShortTestedBudget
import Mathlib.Tactic

/-! Exact recovery of field equality from the designated parity checks.
The recovered pair does not depend on the sampled mask. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPShortFieldParity

open Matrix Finset Cslib.Quantum
open BCSHalting BCSHalting.RecoveryPuncturedDesign BCSHalting.RecoveryDistance
open ProjectionPCPShortTables ProjectionPCPShortVerifier ProjectionPCPShortDecodedBudget
open ProjectionPCPShortWordReadout ProjectionPCPShortParityTransfer
open ProjectionPCPShortTestedBudget ProjectionPCPShortSlots ProjectionPCPShortRepairAverage
open ProjectionPCPFieldSampler ProjectionPCPFieldBitDraw
open scoped BigOperators ComplexOrder

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra Bit F]
variable {m ℓ q s k : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable (basis : F ≃ₗ[Bit] (Fin k → Bit)) (C : Config F m ℓ q)

local notation "I" => (Width k : Name F m ℓ s → Type)

variable (S : ProjectionPCPShortStrategy.Strategy (Width k : Name F m ℓ s → Type) ι κ)
    (D : Decoded S) (r : Draw F m ℓ s)

def parityFailure : ℝ :=
  MixedBlock.prob S.state (D.P (left C r)) (D.Q (right C r))
    (fun a b => evalMap basis C r (read a) ≠ read b)

def maskedFailure (v : Point (Width k (right C r)) Bit) : ℝ :=
  MixedBlock.prob S.state (D.P (left C r)) (D.Q (right C r))
    (fun a b => evalMap basis C r (read a) ⬝ᵥ v.val ≠ read b ⬝ᵥ v.val)

def equalitySlotError (v : Point (Width k (right C r)) Bit) : ℝ :=
  testerMatches S D ⟨equalityConstraint basis C r v, (0 : Fin 2)⟩ +
    testerMatches S D ⟨equalityConstraint basis C r v, (1 : Fin 2)⟩

theorem masked_le (v : Point (Width k (right C r)) Bit) :
    maskedFailure basis C S D r v ≤
      3 * (MixedBlock.prob S.state (D.P (left C r)) (D.Q (left C r)) (· ≠ ·) +
        equalitySlotError basis C S D r v) := by
  let p := drawTranspose basis C r v
  let T := S.alice (.tested (equalityConstraint basis C r v))
  let al := D.P (left C r)
  let dl := D.Q (left C r)
  let dr := D.Q (right C r)
  have hMask : maskedFailure basis C S D r v ≤
      MixedBlock.prob S.state al dr (fun a b => a p ≠ b v) := by
    apply Tuple.prob_mono_supported S.positive
    intro a b hA hB h
    have ha : a ∈ traceCode := by by_contra hbad; exact hA (D.Psupp _ _ hbad)
    have hb : b ∈ traceCode := by by_contra hbad; exact hB (D.Qsupp _ _ hbad)
    have ht := (drawTranspose_eval basis C r (read a) v).trans (read_mask a ha p)
    have hg := read_mask b hb v
    exact fun e => h (ht.trans (e.trans hg.symm))
  have h := designated_chain S.positive al dl T dr (fun a => a p) (fun t => parityEquality t 0)
    (fun b => b v)
  have hTerm : MixedBlock.prob S.state T dr (fun t b => parityEquality t 0 ≠ b v) =
      testerMatches S D ⟨equalityConstraint basis C r v, (1 : Fin 2)⟩ := by
    change MixedBlock.prob S.state _ dr (fun t b => parityEquality t 0 ≠ b v) =
      MixedBlock.prob S.state _ dr (fun t b => parityEquality t 1 ≠ b v)
    exact congrArg (fun g => MixedBlock.prob S.state (S.alice
      (.tested (equalityConstraint basis C r v))) dr g)
      (funext fun t => funext fun b => congrArg (fun q => q ≠ b v) (parityEquality_legal t))
  rw [hTerm] at h
  have hL : MixedBlock.prob S.state T dl (fun t a => parityEquality t 0 ≠ a p) =
      testerMatches S D ⟨equalityConstraint basis C r v, (0 : Fin 2)⟩ := rfl
  rw [hL] at h
  exact hMask.trans (by simpa only [equalitySlotError, ← add_assoc] using h)

theorem parityFailure_le (hk : 2 ≤ k) :
    parityFailure basis C S D r ≤
      6 * (MixedBlock.prob S.state (D.P (left C r)) (D.Q (left C r)) (· ≠ ·) +
        (𝔼 v : Point (Width k (right C r)) Bit, equalitySlotError basis C S D r v)) := by
  have hv : Nonempty (Point (Width k (right C r)) Bit) := by
    let v : Fin k → Bit := fun _ => 1
    have hv : v ≠ 0 := by
      intro h
      exact one_ne_zero (congrFun h ⟨0, by omega⟩)
    exact ⟨⟨v, hv⟩⟩
  let _ := hv
  have hDetect := vector_detection S.positive (D.P (left C r)) (D.Q (right C r))
    (fun a => evalMap basis C r (read a)) read
  change parityFailure basis C S D r ≤
    2 * (𝔼 v : Point (Width k (right C r)) Bit, maskedFailure basis C S D r v) at hDetect
  have h := mean_mono (masked_le basis C S D r)
  rw [← mul_expect, expect_add_distrib, Fintype.expect_const] at h
  linarith only [hDetect, h]

end Papers.LowTotalDegree.ProjectionPCPShortFieldParity
