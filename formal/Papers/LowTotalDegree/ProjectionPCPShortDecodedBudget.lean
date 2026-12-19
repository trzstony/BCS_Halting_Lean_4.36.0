module

public import Papers.LowTotalDegree.ProjectionPCPShortStrategy
public import Papers.LowTotalDegree.ProjectionPCPShortOccurrenceBudget
public import Papers.LowTotalDegree.ProjectionPCPShortWordReadout
public import Papers.LowTotalDegree.ProjectionPCPShortPOVMTransport
import Mathlib.Tactic

/-! Obtain both decoded families from branch 1 and propagate them to
the possibly very biased coordinate tested by branch 2. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPShortDecodedBudget

open Matrix Finset Cslib.Quantum
open BCSHalting BCSHalting.RecoveryPuncturedDesign BCSHalting.RecoveryDistance
open ProjectionPCPShortTables ProjectionPCPShortVerifier ProjectionPCPShortLaw
open ProjectionPCPShortOccurrence ProjectionPCPShortRepairAverage ProjectionPCPShortRepairChain
open ProjectionPCPShortUniformDecode ProjectionPCPShortOccurrenceBudget ProjectionPCPShortStrategy
open ProjectionPCPShortWordReadout ProjectionPCPShortPOVMTransport
open scoped BigOperators ComplexOrder

variable {Name ι κ : Type} {I : Name → Type}
variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable [∀ i, Fintype (I i)] [decI : ∀ i, DecidableEq (I i)]

variable (S : Strategy I ι κ)

def localUniform (i : Name) : ℝ :=
  uniformLoss S.state (fun p => S.alice (.uniform i p)) (rawBob S i)

structure Decoded where
  P : ∀ i, POVM (Point (I i) Bit → Bit) ι
  Q : ∀ i, POVM (Point (I i) Bit → Bit) κ
  Pproj : ∀ i, EndToEnd.IsProjPOVM (P i)
  Qproj : ∀ i, EndToEnd.IsProjPOVM (Q i)
  Psupp : ∀ i w, w ∉ traceCode → (P i).effect w = 0
  Qsupp : ∀ i w, w ∉ traceCode → (Q i).effect w = 0
  point : ∀ i, meanPoint S.state (rawBob S i) (P i) ≤
    sharpBlockConstant 3 * localUniform S i
  pair : ∀ i, pair S.state (P i) (Q i) ≤ sharpBlockConstant 3 * localUniform S i

private theorem average_nonneg {V : Type} (μ : Average V) (f : V → ℝ) (h : ∀ x, 0 ≤ f x) :
    0 ≤ μ.average f := by
  rw [← μ.const 0]
  exact μ.mono h

private theorem expect_nonneg {V : Type} [Fintype V] (f : V → ℝ) (h : ∀ x, 0 ≤ f x) :
    0 ≤ 𝔼 x, f x := by
  rw [Fintype.expect_eq_sum_div_card]
  exact div_nonneg (sum_nonneg fun x _ => h x) (Nat.cast_nonneg _)

set_option maxHeartbeats 500000 in
-- Unfold the actual ordered question and answer alphabets before taking the averages.
omit [(i : Name) → DecidableEq (I i)] in
private theorem uniform_nonneg (μ : Average Name) : 0 ≤ uniformBranch S μ := by
  classical
  apply average_nonneg
  intro i
  unfold uniformLoss
  simp only [Fintype.expect_eq_sum_div_card]
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply sum_nonneg
  intro p _
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply sum_nonneg
  intro k _
  exact prob_nonneg S.positive (S.alice (.uniform i p)) (rawBob S i (entry p k)) _

private theorem repair_nonneg (μ : Average (Coordinate I)) : 0 ≤ repairBranch S μ := by
  unfold repairBranch
  apply div_nonneg _ (by norm_num)
  apply average_nonneg
  intro o
  unfold totalRaw
  exact add_nonneg (add_nonneg (meanRaw_nonneg _ _ _ _ S.positive 0)
    (meanRaw_nonneg _ _ _ _ S.positive 1)) (meanRaw_nonneg _ _ _ _ S.positive 2)

omit [(i : Name) → Fintype (I i)] [(i : Name) → DecidableEq (I i)] in
private theorem constraint_nonneg (μ : Average (Constraint I)) : 0 ≤ constraintBranch S μ := by
  apply average_nonneg
  intro c
  apply expect_nonneg
  intro k
  exact prob_nonneg S.positive (S.alice (.tested c)) (S.bob (c.position k)) _

variable (e : Average Name) (o : Average (Coordinate I)) (c : Average (Constraint I))

theorem loss_bounds :
    0 ≤ shortLoss S e o c ∧
      uniformBranch S e ≤ 3 * shortLoss S e o c ∧
      repairBranch S o ≤ 3 * shortLoss S e o c ∧
      constraintBranch S c ≤ 3 * shortLoss S e o c := by
  have h₁ := uniform_nonneg S e
  have h₂ := repair_nonneg S o
  have h₃ := constraint_nonneg S c
  unfold shortLoss
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [h₁, h₂, h₃]

set_option maxHeartbeats 700000 in
-- The support hypotheses come from the actual branch-1 decoder.
theorem decoded_occurrence_450 (D : Decoded S) (hcard : ∀ i, 2 ≤ Fintype.card (Point (I i) Bit))
    (hName : ∀ f : Name → ℝ, (∀ i, 0 ≤ f i) →
      o.average (fun r => f r.1) ≤ 2 * e.average f) :
    o.average (fun r => decoded S.state (D.P r.1) (rawBob S r.1) r.2) ≤
      450 * sharpBlockConstant 3 * shortLoss S e o c := by
  obtain ⟨hζ, h₁, h₂, _⟩ := loss_bounds S e o c
  have hp : e.average (fun i => meanPoint S.state (rawBob S i) (D.P i)) ≤
      sharpBlockConstant 3 * uniformBranch S e := by
    have h := e.mono D.point
    rwa [Average.scale] at h
  have hq : e.average (fun i => pair S.state (D.P i) (D.Q i)) ≤
      sharpBlockConstant 3 * uniformBranch S e := by
    have h := e.mono D.pair
    rwa [Average.scale] at h
  have hpn (i : Name) : 0 ≤ meanPoint S.state (rawBob S i) (D.P i) :=
    expect_nonneg _ (fun x => prob_nonneg S.positive (D.P i) (rawBob S i x) _)
  have hqn (i : Name) : 0 ≤ pair S.state (D.P i) (D.Q i) :=
    prob_nonneg S.positive (D.P i) (D.Q i) _
  have hp' := hName _ hpn
  have hq' := hName _ hqn
  have hK : 1 ≤ sharpBlockConstant 3 := by norm_num [sharpBlockConstant]
  have hh := mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans hK)
  have hSupp (i : Name) (p : OrderedPair (I i) Bit) (w : Point (I i) Bit → Bit)
      (hW : (D.Q i).effect w ≠ 0) :
      RecoveryTripleDesign.even (block p.val.1 p.val.2) w := by
    have hw : w ∈ traceCode := by by_contra h; exact hW (D.Qsupp i w h)
    obtain ⟨v, rfl⟩ := exists_traceWord_of_mem w hw
    exact traceWord_even v p.property
  apply occurrence_450 S.state id (repaired S) (rawBob S) D.P D.Q o S.positive hcard hSupp hK hζ
  · unfold repairBranch at h₂
    change o.average (fun r => totalRaw S.state r.2 (repaired S r) (rawBob S r.1)) ≤ _
    linarith only [h₂]
  · change o.average (fun r => pair S.state (D.P r.1) (D.Q r.1)) ≤ _
    linarith only [hq, hq', hh]
  · change o.average (fun r => meanPoint S.state (rawBob S r.1) (D.P r.1)) ≤ _
    linarith only [hp, hp', hh]

end Papers.LowTotalDegree.ProjectionPCPShortDecodedBudget
