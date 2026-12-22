module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitExplicitGame
public import Papers.LowTotalDegree.ProjectionPCPShortStrategy
public import Papers.LowTotalDegree.ProjectionPCPShortSlots
public import Papers.LowTotalDegree.ProjectionPCPShortFieldAverages
import Mathlib.Tactic

/-! Match the analytic losses with the exact visible-question law of the
explicit finite projection game. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPShortGameLaw

open Matrix Finset Cslib.Quantum
open BCSHalting.RecoveryPuncturedDesign
open ProjectionPCPShortTables ProjectionPCPShortVerifier ProjectionPCPShortStrategy
open ProjectionPCPShortRepairChain ProjectionPCPShortRepairAverage ProjectionPCPShortOccurrence
open ProjectionPCPShortUniformDecode ProjectionPCPShortSlots ProjectionPCPShortLaw
open ProjectionPCPFieldSampler ProjectionPCPFieldBitDraw ProjectionPCPFieldBitGameCoins
open ProjectionPCPFieldBitLaw ProjectionPCPFieldBitLawLinear ProjectionPCPFieldBitFullMass
open scoped BigOperators ComplexOrder

section Generic

variable {Name₀ : Type} {I₀ : Name₀ → Type}
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable (S : Strategy I₀ ι κ)

def visibleError (x : AliceQuestion I₀ × Coordinate I₀) : ℝ :=
  MixedBlock.prob S.state (S.alice x.1) (S.bob x.2)
    (fun a b => projectedBit x.1 x.2 a ≠ b)

theorem uniform_slot_loss (i : Name₀) (p : OrderedPair (I₀ i) Bit) (j : Fin 3) :
    visibleError S (.uniform i p, ⟨i, entry p j⟩) =
      MixedBlock.prob S.state (S.alice (.uniform i p)) (rawBob S i (entry p j))
        (fun a b => evenTriple a j ≠ b) := by
  unfold visibleError
  let q : AliceQuestion I₀ := .uniform i p
  apply congrArg (MixedBlock.prob S.state (S.alice q) (S.bob (q.position j)))
  funext a b
  exact congrArg (fun u => u ≠ b) (projectedBit_at q j a)

theorem repair_slot_loss (o : Coordinate I₀) (t : Partner o.2) (j : Fin 3) :
    visibleError S (.repair o.1 (chosenPair o.2 t), ⟨o.1, entry (chosenPair o.2 t) j⟩) =
      raw S.state (repaired S o t) (rawBob S o.1) (chosenPair o.2 t) j := by
  unfold visibleError raw
  let q : AliceQuestion I₀ := .repair o.1 (chosenPair o.2 t)
  apply congrArg (MixedBlock.prob S.state (S.alice q) (S.bob (q.position j)))
  funext a b
  exact congrArg (fun u => u ≠ b) (projectedBit_at q j a)

end Generic

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {m ℓ q s k : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local notation "I" => (Width k : Name F m ℓ s → Type)

variable (C : Config F m ℓ q) (hs : 0 < s)
  (hm : 0 < m) (hℓ : 0 < ℓ) (hq : 4 < Fintype.card F)

private theorem expect_instances {J : Type} (A B : Fintype J) (f : J → ℝ) :
    (letI := A; 𝔼 t, f t) = (letI := B; 𝔼 t, f t) := by
  cases Subsingleton.elim A B
  rfl

set_option maxHeartbeats 400000 in
-- Expose only this branch of the dependent sampler.
theorem uniform_loss_exact (S : Strategy I ι κ) :
    let e := ProjectionPCPShortFieldAverages.endpoint (s := s) C hm hℓ hs hq
    ProjectionPCPShortStrategy.uniformBranch («I» := I) S e =
      uniformMean (s := s) (k := k) C (visibleError S) := by
  dsimp only
  unfold uniformBranch ProjectionPCPShortFieldAverages.endpoint
  dsimp only
  unfold uniformMean endpointAverage
  refine congrArg (average (s := s) C) (funext fun r => ?_)
  let loss := fun i : Name F m ℓ s =>
    uniformLoss S.state (fun p => S.alice (.uniform i p)) (rawBob S i)
  have h (i : Fin 2) :
      (𝔼 p : OrderedPair (Width k (ProjectionPCPFieldBitGameCoins.endpoint C r i)) Bit,
        𝔼 t : Fin 3, visibleError S (uniformQuestions C ⟨r, ⟨i, (p, t)⟩⟩)) =
      loss (ProjectionPCPFieldBitGameCoins.endpoint C r i) := by
    simp only [uniformQuestions, uniform_slot_loss, loss, uniformLoss]
    exact expect_instances _ _ _
  simp_rw [h]
  change (loss (left C r) + loss (right C r)) / 2 = _
  rw [Fintype.expect_eq_sum_div_card, Fin.sum_univ_two, Fintype.card_fin]
  have hn : (1 : Fin 2) ≠ 0 := by decide
  simp only [ProjectionPCPFieldBitGameCoins.endpoint, ite_true,
    ite_eq_right hn, Nat.cast_ofNat]

private theorem slot_average {J : Type} [Fintype J] (f : J → Fin 3 → ℝ) :
    3⁻¹ * ((𝔼 t, f t 0) + (𝔼 t, f t 1) + (𝔼 t, f t 2))
      = 𝔼 t, 𝔼 i : Fin 3, f t i := by
  have h (t : J) : (𝔼 i : Fin 3, f t i) = (f t 0 + f t 1 + f t 2) / 3 := by
    simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fin, Fin.sum_univ_three, Nat.cast_ofNat]
  simp_rw [h]
  rw [← Finset.expect_div]
  simp only [Finset.expect_add_distrib, div_eq_mul_inv, mul_comm (3⁻¹ : ℝ)]

variable [Algebra Bit F]
variable (basis : F ≃ₗ[Bit] (Fin k → Bit))
  (linRead : F →ₗ[Bit] Bit) (hRead : linRead 1 = 1) (sign : Fin ℓ → Fin 3 → Bool)
  (hk : 2 ≤ k)

set_option maxHeartbeats 400000 in
-- Expose only this branch of the dependent sampler.
theorem repair_loss_exact (S : Strategy I ι κ) :
    let c := ProjectionPCPShortFieldAverages.constraint C hm hℓ hs hq basis linRead hRead sign hk
    ProjectionPCPShortStrategy.repairBranch («I» := I) S (occurrenceLaw c) =
      repairMean (s := s) (k := k) basis C linRead hs hRead sign (visibleError S) := by
  dsimp only
  unfold repairBranch occurrenceLaw uniformSlot
    ProjectionPCPShortFieldAverages.constraint repairMean occurrenceAverage
  dsimp only
  rw [div_eq_mul_inv, mul_comm, ← constraintAverage_scale]
  apply congrArg (constraintAverage basis C linRead hs hRead sign)
  funext r c₀
  rw [mul_expect]
  apply Finset.expect_congr rfl
  intro k _
  simp only [coordinate, repair_slot_loss, totalRaw, meanRaw]
  exact slot_average (fun (t : Partner (c₀.position k).2) i =>
    raw S.state (repaired S (c₀.position k) t) (rawBob S (c₀.position k).1)
      (chosenPair (c₀.position k).2 t) i)

set_option maxHeartbeats 400000 in
-- Expose only this branch of the dependent sampler.
theorem tested_loss_exact (S : Strategy I ι κ) :
    let c := ProjectionPCPShortFieldAverages.constraint C hm hℓ hs hq basis linRead hRead sign hk
    ProjectionPCPShortStrategy.constraintBranch («I» := I) S c =
      testedMean (s := s) (k := k) basis C linRead hs hRead sign (visibleError S) := by
  dsimp only
  unfold constraintBranch ProjectionPCPShortFieldAverages.constraint testedMean
    occurrenceAverage
  simp only [visibleError, constraintLoss_actual]

set_option maxHeartbeats 500000 in
-- Elaboration matches the dependent law projections across the finite game.
theorem exact_short_loss (S : Strategy I ι κ) :
    let e := ProjectionPCPShortFieldAverages.endpoint (s := s) C hm hℓ hs hq
    let c := ProjectionPCPShortFieldAverages.constraint C hm hℓ hs hq basis linRead hRead sign hk
    ProjectionPCPShortStrategy.shortLoss («I» := I) S e (occurrenceLaw c) c =
      shortAverage (s := s) (k := k) basis C linRead hs hRead sign (visibleError S) := by
  dsimp only
  unfold shortLoss shortAverage
  rw [uniform_loss_exact C hs hm hℓ hq S,
    repair_loss_exact C hs hm hℓ hq basis linRead hRead sign hk S,
    tested_loss_exact C hs hm hℓ hq basis linRead hRead sign hk S]

end Papers.LowTotalDegree.ProjectionPCPShortGameLaw
