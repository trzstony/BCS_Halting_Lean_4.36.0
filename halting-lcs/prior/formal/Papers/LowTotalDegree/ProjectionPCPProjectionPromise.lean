module

public import Papers.LowTotalDegree.ProjectionPCPActualDecodedWire
public import Papers.LowTotalDegree.ProjectionPCPCompactGame
import Mathlib.Tactic

/-! The objective promise problem on explicit rational projection tables,
and polynomial-time composition from an exact uniform ticket emitter. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPProjectionPromise

open Turing.MultiTapeTM Cslib.Logic.PL Cslib.Complexity QuantumParallelRepetition
open ProjectionPCPShortExplicitPerfect ProjectionPCPShortDeterministicSupport
open ProjectionPCPShortXORInputs ProjectionPCPShortTables ProjectionPCPDecodedWire
open ProjectionPCPFieldBitNativeFieldLabel ProjectionPCPNativeTicketTable
open Finset

theorem perfect_value_one {X Y A B : Type}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] (G : Game X Y A B) (h : PerfectPolicy G) :
    entangledValue G = 1 := by
  obtain ⟨a, b, hp⟩ := h
  let S := deterministic G a b
  have hs : S.winProbability = 1 := by
    unfold S Strategy.winProbability
    simp_rw [local_score G a b]
    have he (x : X) (y : Y) :
        G.questionWeight x y *
          (if G.predicate x y (a x) (b y) = true then (1 : ℝ) else 0) = G.questionWeight x y := by
      by_cases hxy : 0 < G.questionWeight x y
      · simp only [ite_eq_left (hp x y hxy), mul_one]
      · have hz := le_antisymm (le_of_not_gt hxy) (G.weight_nonneg x y)
        rw [hz, zero_mul]
    simp_rw [he]
    exact G.weight_normalized
  apply le_antisymm (entangledValue_le_one G)
  rw [← hs]
  exact le_csSup (winProbabilities_bddAbove G) ⟨S, rfl⟩

def problem (gap : ℝ) (hg : 0 < gap) : PromiseProblem Wire where
  yes := {t | ∃ h : Valid t, PerfectPolicy (asGame binaryBit t h)}
  no := {t | ∃ h : Valid t, entangledValue (asGame binaryBit t h) ≤ 1 - gap}
  disjoint := by
    rw [Set.disjoint_left]
    rintro t ⟨h, hyes⟩ ⟨h', hno⟩
    have he : entangledValue (asGame binaryBit t h') = 1 :=
      perfect_value_one _ hyes
    linarith

def wireEncoding : Wire ↪ List Bool :=
  encPair encNat ticketsEncoding

end Papers.LowTotalDegree.ProjectionPCPProjectionPromise
