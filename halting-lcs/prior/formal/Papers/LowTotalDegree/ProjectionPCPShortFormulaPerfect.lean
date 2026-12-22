module

public import Papers.LowTotalDegree.ProjectionPCPShortExplicitPerfect
import Mathlib.Tactic

/-! Perfect classical policies for the finite rational short projection game,
obtained from an actual satisfying assignment to the input formula. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPShortFormulaPerfect

open Cslib.Logic.PL QuantumParallelRepetition
open ProjectionPCPShortTables
open ProjectionPCPFieldSampler ProjectionPCPFieldFromFormula
open ProjectionPCPFieldBitExplicitGame ProjectionPCPFieldBitClauses
open ProjectionPCPShortExplicitPerfect

variable {F V : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra Bit F]
variable {m q s k h : ℕ}
variable (φ : CNF V) (hφ : 0 < φ.length)
    (h₃ : ∀ c ∈ φ, c.length = 3)
    (place : V ↪ (Fin m → Fin h)) (grid : Fin h → F)
    (label : F ≃ Fin q)
    (a : Fin 3 → F) (ha : Function.Injective a) (b : Fin 4 → F) (hb : Function.Injective b)
    (hm : 1 ≤ m) (hs : 1 ≤ s)
    (basis : F ≃ₗ[Bit] (Fin k → Bit)) (linRead : F →ₗ[Bit] Bit)
    (hRead : linRead 1 = 1) (hk : 2 ≤ k) (hq : 4 < Fintype.card F)

local notation "C" => formulaConfig φ h₃ (fun v => grid ∘ place v) label a ha b hb
local notation "signs" => formulaSigns φ h₃
local notation "G" => game basis C linRead hs hRead signs hk hm hφ hq

set_option maxHeartbeats 2500000 in
-- Elaboration compares the dependent supported question types of the interpolated field game.
theorem finite_perfect (hg : Function.Injective grid)
    (hSize : 3 * (m * (h - 1)) < 2 ^ s) (hSat : φ.Satisfiable) :
    ∃ (a' : AliceName basis C linRead hs hRead signs → Fin 4)
      (b' : BobName basis C linRead hs hRead signs → Bit),
      (deterministic G a' b').winProbability = 1 := by
  have hZero : readBit linRead 0 = false := by simp [readBit, map_zero]
  have hOne : readBit linRead 1 = true := by simp [readBit, hRead]
  have hPerfect := perfect_of_satisfiable φ h₃ place grid hg label a ha b hb s hSize
    (readBit linRead) hZero hOne hSat
  exact perfect_explicit_tables basis C linRead hs hRead signs hk hm hφ hq hPerfect

end Papers.LowTotalDegree.ProjectionPCPShortFormulaPerfect
