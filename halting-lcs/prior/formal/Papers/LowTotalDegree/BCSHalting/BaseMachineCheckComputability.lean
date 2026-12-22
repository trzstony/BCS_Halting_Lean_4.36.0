module

public import Papers.LowTotalDegree.BCSHalting.BaseMachineRowComputability
public import Papers.LowTotalDegree.BCSHalting.BaseNumericGroupRelators
public import Papers.LowTotalDegree.BCSHalting.HaltingCompiledGapOrdered
import Mathlib.Tactic

/-! Exact uniform numeric generator for the free words checked by the
compiled machine's normal-closure certificate search. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.BaseMachineCheckComputability

open Turing Encodable
open BaseMachineRowComputability BaseNumericGroupRelators
open BaseSolutionPresentationOrdered HaltingCompiledGapOrdered
open MatrixMachineWitness (machineRelators markedWord)
open PrecisionMachineChecks (checks)

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Primcodable Γ] [Primcodable Λ] [Fintype Γ] [Fintype Λ]

def machineCheck (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (p : List Γ × ℕ) : RawWord :=
  checkWord (fun u i => machineRow n k hk M (u, i)) p.1 p.2

theorem machineCheck_computable (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) :
    Computable (machineCheck n k hk M) :=
  checkWord_computable _ (machineRow_computable n k hk M).to₂

set_option maxSynthPendingDepth 40 in
set_option synthInstance.maxSize 400 in
/-- The check compiler uses the exact relator IDs already consumed by
the existing certificate search, including the ordered incidence subtype encoding. -/
theorem machineCheck_exact (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (u : List Γ)
    (c : checkIdx (compiled (machineRelators (n + 1)
      (checks n k hk (EJPrecisionBounds.bounds n) M u) M u) (markedWord (n + 1)))) :
    let R := machineRelators (n + 1) (checks n k hk (EJPrecisionBounds.bounds n) M u) M u
    let W := markedWord (n + 1)
    FreeGroup.mk (machineCheck n k hk M (u, encode c)) =
      codeHom (relator (compiled R W) (ordered R W) c) := by
  let R := machineRelators (n + 1) (checks n k hk (EJPrecisionBounds.bounds n) M u) M u
  let W := markedWord (n + 1)
  exact checkWord_exact (compiled R W)
    (fun u i => machineRow n k hk M (u, i)) u (ordered R W)
    (machineRow_exact n k hk M u) c

end Papers.LowTotalDegree.BCSHalting.BaseMachineCheckComputability
