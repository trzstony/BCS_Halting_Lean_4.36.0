module

public import Papers.LowTotalDegree.ProjectionPCPShortDecodedBudget
public import Papers.LowTotalDegree.ProjectionPCPShortSlots
public import Papers.LowTotalDegree.ProjectionPCPShortConstraintTransfer
import Mathlib.Tactic

/-! On tested constraints compare Alice's reported bit to the decoded
Bob bit through exactly three links. The pullback is the real occurrence
law, including hidden equality masks and repeated constraints. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPShortTestedBudget

open Matrix Finset Cslib.Quantum
open BCSHalting BCSHalting.RecoveryPuncturedDesign BCSHalting.RecoveryDistance
open ProjectionPCPShortTables ProjectionPCPShortVerifier ProjectionPCPShortLaw
open ProjectionPCPShortSlots
open ProjectionPCPShortOccurrenceBudget ProjectionPCPShortRepairChain
open ProjectionPCPShortStrategy ProjectionPCPShortDecodedBudget ProjectionPCPShortConstraintTransfer
open scoped BigOperators ComplexOrder

variable {Name ι κ : Type} {I : Name → Type}
variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

variable (S : Strategy I ι κ) (D : Decoded S)

def testerMatches (x : Slot I) : ℝ :=
  let y := coordinate x
  MixedBlock.prob S.state (S.alice (.tested x.1)) (D.Q y.1)
    (fun t w => x.1.kind.read t x.2 ≠ w y.2)

theorem tester_chain (x : Slot I) :
    testerMatches S D x ≤ 3 * (constraintLoss S x.1 x.2 +
      decoded S.state (D.P (coordinate x).1) (rawBob S (coordinate x).1) (coordinate x).2 +
      pair S.state (D.P (coordinate x).1) (D.Q (coordinate x).1)) := by
  exact occurrence_chain S.positive (S.alice (.tested x.1)) (S.bob (coordinate x))
    (D.P (coordinate x).1) (D.Q (coordinate x).1)
    (fun t => x.1.kind.read t x.2) (fun w => w (coordinate x).2)

theorem tested_error_bound (e : Average Name) (c : Average (Constraint I))
    (hcard : ∀ i, 2 ≤ Fintype.card (Point (I i) Bit))
    (hName : ∀ f : Name → ℝ, (∀ i, 0 ≤ f i) →
      (occurrenceLaw c).average (fun r => f r.1) ≤ 2 * e.average f) :
    (uniformSlot c).average (testerMatches S D) ≤
      3 * (3 + 450 + 6) * sharpBlockConstant 3 * shortLoss S e (occurrenceLaw c) c := by
  let o := occurrenceLaw c
  obtain ⟨hζ, h₁, _, h₃⟩ := loss_bounds S e o c
  have hK : 1 ≤ sharpBlockConstant 3 := by norm_num [sharpBlockConstant]
  have hζ' : shortLoss S e o c ≤ sharpBlockConstant 3 * shortLoss S e o c := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hK) hζ]
  have hOcc := decoded_occurrence_450 S e o c D hcard hName
  have hPair := e.mono D.pair
  rw [Average.scale] at hPair
  have hNonneg (i : Name) : 0 ≤ pair S.state (D.P i) (D.Q i) :=
    prob_nonneg S.positive (D.P i) (D.Q i) _
  have hO := hName _ hNonneg
  have hFirst := mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans hK)
  have hTransfer := (uniformSlot c).mono (tester_chain S D)
  simp only [Average.scale, Average.add] at hTransfer
  change (uniformSlot c).average (testerMatches S D) ≤
    3 * (constraintBranch S c +
      o.average (fun y => decoded S.state (D.P y.1) (rawBob S y.1) y.2) +
      o.average (fun y => pair S.state (D.P y.1) (D.Q y.1))) at hTransfer
  change e.average (fun i => pair S.state (D.P i) (D.Q i)) ≤
    sharpBlockConstant 3 * uniformBranch S e at hPair
  linarith only [hTransfer, h₃, hOcc, hO, hPair, hFirst, hζ']

end Papers.LowTotalDegree.ProjectionPCPShortTestedBudget
