module

public import Papers.LowTotalDegree.BCSHalting.PrecisionCompiledConsequences
public import Papers.LowTotalDegree.BCSHalting.MatrixMachineBase
import Mathlib.Tactic

/-! Wire the actual finite §6 checks into the existing machine layout as
its additional true relators. The marked word and four kill words are
the existing concrete expressions. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionMachineChecks

open Turing TableauPeriodicAlgebra MatrixMachineWitness
open PrecisionFiniteCompiler PrecisionCanonicalWords
open HaltingGroupWitness (Word value)
open BaseGame QuantumParallelRepetition

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]

def machineSetup (n k : ℕ) (M : TM0.Machine Γ Λ) (u : List Γ) : Setup n :=
  setup n k (equationsOf M u) FourRelatorCompiler.witness

def machineOutput (n k : ℕ) (hk : 0 < k) (h : Bounds n) (M : TM0.Machine Γ Λ)
    (u : List Γ) : Run (n + 1) :=
  output hk (machineSetup n k M u) h

abbrev CheckIndex (n k : ℕ) (hk : 0 < k) (h : Bounds n) (M : TM0.Machine Γ Λ)
    (u : List Γ) := Fin (machineOutput n k hk h M u).1.length

def checks (n k : ℕ) (hk : 0 < k) (h : Bounds n) (M : TM0.Machine Γ Λ)
    (u : List Γ) (i : CheckIndex n k hk h M u) : Word (Letter (n + 1)) :=
  (machineOutput n k hk h M u).1.get i

theorem checks_true (n k : ℕ) (hk : 0 < k) (h : Bounds n) (M : TM0.Machine Γ Λ)
    (u : List Γ) (i : CheckIndex n k hk h M u) :
    value (letterValue (n + 1) (FreeAlgebra.ι (ZMod 2))) (checks n k hk h M u i) = 1 :=
  output_checks_true n k hk (equationsOf M u) FourRelatorCompiler.witness h _ (List.get_mem ..)

theorem tolerance_pos (n k : ℕ) (hk : 0 < k) (h : Bounds n) (M : TM0.Machine Γ Λ)
    (u : List Γ) : 0 < (machineOutput n k hk h M u).2 :=
  output_positive hk (machineSetup n k M u) h

theorem halts_base_perfect (n k : ℕ) (hk : 0 < k) (h : Bounds n) (M : TM0.Machine Γ Λ)
    (u : List Γ) (hhalt : (TM0.eval M u).Dom) :
    ∃ T : Strategy (game (MatrixMachineBase.layout (n + 1) (checks n k hk h M u) M u)),
      T.winProbability = 1 :=
  MatrixMachineBase.halts_base_perfect (n + 1) (checks n k hk h M u) M u
    (checks_true n k hk h M u) hhalt

end Papers.LowTotalDegree.BCSHalting.PrecisionMachineChecks
