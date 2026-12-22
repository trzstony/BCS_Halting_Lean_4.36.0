module

public import Papers.LowTotalDegree.ProjectionPCPChosenParameters
public import Papers.LowTotalDegree.ProjectionPCPShortFormulaPerfect
import Mathlib.Tactic

/-! A finite rational verifier at the manuscript's exact field size.
This declaration makes no algorithmic claim about its noncomputable choices. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPShortChosenGame

open Cslib.Logic.PL QuantumParallelRepetition
open ProjectionPCPFieldBitChosenField ProjectionPCPChosenParameters
open ProjectionPCPFieldFromFormula ProjectionPCPFieldBitExplicitGame
open ProjectionPCPShortExplicitPerfect ProjectionPCPShortTables

local instance (n : ℕ) : DecidableEq (F n) := Classical.decEq _

def read (n : ℕ) : F n →ₗ[Bit] Bit := (read_exists n).choose

theorem read_one (n : ℕ) : read n 1 = 1 := (read_exists n).choose_spec

variable {V : Type} [Fintype V] (n : ℕ) (hn : 2 < n) (hV : Fintype.card V ≤ n)
  (φ : CNF V) (hφ : 0 < φ.length) (h₃ : ∀ c ∈ φ, c.length = 3)

def chosenConfig : ProjectionPCPFieldSampler.Config (F n) (outerDim n) φ.length (fieldSize n) :=
  formulaConfig φ h₃ (fun v => grid n hn ∘ place n hn hV v)
    (labels n) (points3 n) (points3 n).injective (points4 n) (points4 n).injective

theorem chosen_inner (n : ℕ) (hn : 2 < n) : 0 < innerDim n :=
  (by have := inner_two n hn; omega)

local notation "C" => (chosenConfig n hn hV φ h₃)
local notation "hs" => (chosen_inner n hn)
local notation "aName" =>
  AliceName (basis n) C (read n) hs (read_one n) (formulaSigns φ h₃)
local notation "bName" =>
  BobName (basis n) C (read n) hs (read_one n) (formulaSigns φ h₃)

def chosenGame (hNonempty : 0 < φ.length) : Game aName bName (Fin 4) Bit :=
  game (basis n) C (read n) hs (read_one n) (formulaSigns φ h₃) (bits_two n)
    (outer_pos n hn) hNonempty (card_large n)

set_option maxHeartbeats 2000000 in
-- Match the proof-indexed finite supports of the chosen field and the generic formula game.
theorem chosen_perfect (hSat : φ.Satisfiable) :
    ∃ (a : aName → Fin 4) (b : bName → Bit),
      (deterministic (chosenGame n hn hV φ h₃ hφ) a b).winProbability = 1 := by
  exact ProjectionPCPShortFormulaPerfect.finite_perfect φ hφ h₃
    (place n hn hV) (grid n hn) (labels n) (points3 n) (points3 n).injective
    (points4 n) (points4 n).injective (outer_pos n hn) hs
    (basis n) (read n) (read_one n) (bits_two n) (card_large n)
    (grid n hn).injective (cubic_lt n) hSat

end Papers.LowTotalDegree.ProjectionPCPShortChosenGame
