module

public import Papers.LowTotalDegree.ProjectionPCPCompactGame
import Mathlib.Tactic

/-! The compact PCP game and all of its repetitions have the literal
graph-of-a-projection predicate needed by the XOR decoder. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPCompactGraph

open Cslib.Logic.PL QuantumParallelRepetition
open ProjectionPCPCompactCNF ProjectionPCPCompactGame ProjectionPCPChosenParameters
open ProjectionPCPShortChosenGame ProjectionPCPFieldBitChosenField
open ProjectionPCPFieldFromFormula ProjectionPCPFieldBitExplicitGame
open ProjectionPCPShortVerifier ProjectionPCPShortTables

local instance (k : ℕ) : DecidableEq (F k) := Classical.decEq _

variable (φ : CNF ℕ) (hφ : 0 < φ.length) (h₃ : ∀ c ∈ φ, c.length = 3)

local notation "n" => (size φ)
local notation "ψ" => (formula φ)
local notation "hn" => (size_gt_two φ hφ)
local notation "C" => (chosenConfig n hn (card_le_size φ) ψ (width φ h₃))
local notation "hs" => (chosen_inner n hn)
local notation "signs" => (formulaSigns ψ (width φ h₃))
local notation "AQ" => (AliceName (basis n) C (read n) hs (read_one n) signs)
local notation "BQ" => (BobName (basis n) C (read n) hs (read_one n) signs)

abbrev AliceTicket := AQ
abbrev BobTicket := BQ

def wireRational (x : AQ) (y : BQ) : ℚ :=
  wireMass (basis n) C (read n) hs (read_one n) signs x y

theorem wireRational_cast (x : AQ) (y : BQ) :
    (wireGame φ hφ h₃).questionWeight x y = (wireRational φ hφ h₃ x y : ℝ) := rfl

def projectAnswer (x : AQ) (y : BQ) (a : Fin 4) : Bit :=
  projectedBit x.val y.val a

theorem graph (x : AQ) (y : BQ) (a : Fin 4) (b : Bit) :
    (wireGame φ hφ h₃).predicate x y a b = true ↔ b = projectAnswer φ hφ h₃ x y a := by
  change decide (projectedBit x.val y.val a = b) = true ↔ b = projectedBit x.val y.val a
  constructor
  · intro h
    exact (of_decide_eq_true h).symm
  · intro h
    exact decide_eq_true h.symm

def repeatProject (t : ℕ) (xs : Fin t → AQ) (ys : Fin t → BQ)
    (as : Fin t → Fin 4) : Fin t → Bit :=
  fun i => projectAnswer φ hφ h₃ (xs i) (ys i) (as i)

theorem repeated_graph (t : ℕ) (xs : Fin t → AQ) (ys : Fin t → BQ)
    (as : Fin t → Fin 4) (bs : Fin t → Bit) :
    ((wireGame φ hφ h₃).repeat t).predicate xs ys as bs = true ↔
      bs = fun i => projectAnswer φ hφ h₃ (xs i) (ys i) (as i) :=
  BCSHalting.ThreePlayerXORRepetition.repeat_projection (wireGame φ hφ h₃)
    (projectAnswer φ hφ h₃) (graph φ hφ h₃) t xs ys as bs

end Papers.LowTotalDegree.ProjectionPCPCompactGraph
