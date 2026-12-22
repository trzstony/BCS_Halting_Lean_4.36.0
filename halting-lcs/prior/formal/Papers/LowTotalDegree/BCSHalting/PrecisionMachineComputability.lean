module

public import Papers.LowTotalDegree.BCSHalting.PrecisionSetupComputability
public import Papers.LowTotalDegree.BCSHalting.PrimitiveTilingPrograms
public import Papers.LowTotalDegree.BCSHalting.PrimitiveTableauCompiler
public import Papers.LowTotalDegree.BCSHalting.PrecisionMachineChecks
import Mathlib.Tactic

/-! A total computable map on variable machine tapes, producing exactly
the additional §6 relators and tolerance, plus the four original kill words. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionMachineComputability

open Turing Primrec
open PrecisionMachineChecks PrecisionSetupComputability PrecisionFiniteCompiler
open TableauPeriodicAlgebra (equationsOf)
open PrecisionOutputComputability PrimitiveTilingPrograms PrimitiveTransvectionWords
open PrimitiveTableauCompiler PrecisionCircuitPrograms MatrixMachineWitness
open PrimitiveGaussianCodes (RatCode)
open HaltingGroupWitness (Word)

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Primcodable Γ] [Primcodable Λ] [Fintype Γ] [Fintype Λ]

def machinePrograms (M : TM0.Machine Γ Λ) (u : List Γ) : List PrecisionProgramConstructors.Code :=
  equationPrograms (TableauPeriodicRules.compile M u)

theorem machinePrograms_exact (M : TM0.Machine Γ Λ) (u : List Γ) :
    machinePrograms M u = (List.ofFn (equationsOf M u)).map program :=
  equationPrograms_exact _

theorem machinePrograms_rec (M : TM0.Machine Γ Λ) : Primrec (machinePrograms M) :=
  equationPrograms_rec.comp (compile_rec M)

def machineWireOutput (n k : ℕ) (hk : 0 < k) (h : Bounds n) (M : TM0.Machine Γ Λ)
    (u : List Γ) : PrecisionOutputComputability.Code (n + 1) :=
  rawOutput hk (wireSetup n k (machinePrograms M u)) h

theorem machineWireOutput_exact (n k : ℕ) (hk : 0 < k) (h : Bounds n) (M : TM0.Machine Γ Λ)
    (u : List Γ) :
    decode (machineWireOutput n k hk h M u) = machineOutput n k hk h M u := by
  rw [machineWireOutput, machinePrograms_exact, wireSetup_exact, rawOutput_exact]
  rfl

theorem machineWireOutput_computable (n k : ℕ) (hk : 0 < k) (h : Bounds n)
    (M : TM0.Machine Γ Λ) : Computable (machineWireOutput n k hk h M) :=
  (wireOutput_computable n k hk h).comp (machinePrograms_rec M).to_comp

def machineWireKills (n : ℕ) (M : TM0.Machine Γ Λ) (u : List Γ) : List (Word (Letter n)) :=
  (machinePrograms M u).map (codedKill n)

theorem machineWireKills_exact (n : ℕ) (M : TM0.Machine Γ Λ) (u : List Γ) :
    machineWireKills n M u = (List.ofFn (equationsOf M u)).map (killWord n) := by
  rw [machineWireKills, machinePrograms_exact, List.map_map]
  simp only [Function.comp_def, codedKill_exact]

theorem machineWireKills_rec (n : ℕ) (M : TM0.Machine Γ Λ) :
    Primrec (machineWireKills n M) :=
  list_map (machinePrograms_rec M) ((codedKill_rec n).comp snd).to₂

def machineWireFull (n k : ℕ) (hk : 0 < k) (h : Bounds n) (M : TM0.Machine Γ Λ)
    (u : List Γ) : List (Word (Letter (n + 1))) × RatCode :=
  let X := machineWireOutput n k hk h M u
  (X.1 ++ machineWireKills (n + 1) M u, X.2)

theorem machineWireFull_computable (n k : ℕ) (hk : 0 < k) (h : Bounds n)
    (M : TM0.Machine Γ Λ) : Computable (machineWireFull n k hk h M) := by
  have hX := machineWireOutput_computable n k hk h M
  exact (Computable.list_append.comp (Computable.fst.comp hX)
    (machineWireKills_rec (n + 1) M).to_comp).pair (Computable.snd.comp hX)

/-- The exact matrix presentation and the positive tolerance, in a single
uniform word-list serialization. No word reduction or relator reordering is used. -/
theorem machineWireFull_exact (n k : ℕ) (hk : 0 < k) (h : Bounds n)
    (M : TM0.Machine Γ Λ) (u : List Γ) :
    let C := machineWireFull n k hk h M u
    C.1 = (machineOutput n k hk h M u).1 ++
      List.ofFn (fun i : Fin 4 => machineRelators (n + 1) (checks n k hk h M u) M u (.inr i)) ∧
    PrimitiveGaussianCodes.ratValue C.2 = (machineOutput n k hk h M u).2 := by
  have hOutput := machineWireOutput_exact n k hk h M u
  have hWords := congrArg Prod.fst hOutput
  refine ⟨?_, congrArg Prod.snd hOutput⟩
  change (machineWireOutput n k hk h M u).1 ++ machineWireKills (n + 1) M u = _
  rw [show (machineWireOutput n k hk h M u).1 = (machineOutput n k hk h M u).1 from hWords,
    machineWireKills_exact, List.map_ofFn]
  rfl

theorem machineWireFull_tolerance_pos (n k : ℕ) (hk : 0 < k) (h : Bounds n)
    (M : TM0.Machine Γ Λ) (u : List Γ) :
    0 < PrimitiveGaussianCodes.ratValue (machineWireFull n k hk h M u).2 := by
  rw [(machineWireFull_exact n k hk h M u).2]
  exact tolerance_pos n k hk h M u

end Papers.LowTotalDegree.BCSHalting.PrecisionMachineComputability
