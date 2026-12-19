module

public import Papers.LowTotalDegree.BCSHalting.BaseLayoutNumericRows
public import Papers.LowTotalDegree.BCSHalting.BaseLayoutNumericTable
import Mathlib.Tactic

/-! Uniform numeric access to the actual machine-varying base LCS rows.
The input second coordinate is the row's existing natural-number code. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.BaseMachineRowComputability

open Encodable Turing BaseLayoutNumericRows BaseLayoutNumericTable
open MatrixMachineWitness (machineRelators markedWord)
open HaltingGroupWitness (markedConjDecidableEq j)
open PrecisionMachineChecks (checks)
open MatrixMachineBase (signedRelators)
open BaseRowOrder HaltingLinearCompiler

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Primcodable Γ] [Primcodable Λ] [Fintype Γ] [Fintype Λ]

def markerCode (n : ℕ) : ℕ := encode (j (MatrixMachineWitness.Letter (n + 1)))

def machineRow (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ)
    (p : List Γ × ℕ) : List ℕ × Bool :=
  row (machineTable n k hk M p.1, markerCode n) p.2

theorem machineRow_computable (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) :
    Computable (machineRow n k hk M) :=
  row_rec.to_comp.comp
    (((machineTable_computable n k hk M).comp Computable.fst).pair
      (Computable.const (markerCode n))) Computable.snd

set_option maxSynthPendingDepth 30 in
/-- The numeric word includes exactly the compiled row variables, in their
existing order; the sign is the actual base game parity. -/
theorem machineRow_exact (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (u : List Γ)
    (q : MatrixMachineBase.Row (n + 1)
      (signedRelators (n + 1) (checks n k hk (EJPrecisionBounds.bounds n) M u) M u)) :
    let c := checks n k hk (EJPrecisionBounds.bounds n) M u
    let r := signedRelators (n + 1) c M u
    let _ : DecidableEq (ConjIdx r) := markedConjDecidableEq
      (machineRelators (n + 1) c M u) (markedWord (n + 1))
    let O := compiledOrder (linearOrder r (j _)) (conjugacy r (j _))
    machineRow n k hk M (u, encode q) =
      ((O.letters q).map encode, (MatrixMachineBase.layout (n + 1) c M u).rhs q) := by
  let c := checks n k hk (EJPrecisionBounds.bounds n) M u
  let r := signedRelators (n + 1) c M u
  let _ : DecidableEq (IC r) := markedConjDecidableEq
    (machineRelators (n + 1) c M u) (markedWord (n + 1))
  exact row_exact r _ _ (machineTable_exact n k hk M u) q

end Papers.LowTotalDegree.BCSHalting.BaseMachineRowComputability
