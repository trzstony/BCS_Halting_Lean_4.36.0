module

public import Papers.LowTotalDegree.ProjectionPCPShortNativeBranchExact
public import Papers.LowTotalDegree.ProjectionPCPShortNativeConstraintLoops
public import Papers.LowTotalDegree.ProjectionPCPFieldBitTicketDenominators
import Mathlib.Tactic

/-! The native occurrence expansion emits precisely one tested ticket
and the exact repair list at every slot of every original coin row. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPShortNativeConstraintExact

open Finset Papers.LowTotalDegree.Tuple BCSHalting.RecoveryPuncturedDesign
open ProjectionPCPFieldBitDraw ProjectionPCPShortVerifier ProjectionPCPShortTables
open ProjectionPCPFieldBitNativeCoordinateCodec ProjectionPCPFieldBitNativeMaskExact
open ProjectionPCPFieldBitNativeMaskWords ProjectionPCPShortOccurrence
open ProjectionPCPShortNativeBranch ProjectionPCPShortNativeRowCodec
open ProjectionPCPShortNativeSlots ProjectionPCPShortNativeVisibleCodec
open ProjectionPCPNativeTicketTable ProjectionPCPShortNativeBranchExact
open ProjectionPCPShortNativeConstraintLoops ProjectionPCPFieldBitCoinMass
open ProjectionPCPFieldBitTicketDenominators ProjectionPCPFieldSampler

local notation "Bit" => ZMod 2

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m ℓ s k : ℕ}

local notation "Names" => Name F m ℓ s
local notation "Widths" => (Width k : Names → Type)
local notation "Row" => Constraint Widths

def semanticCase (key : Names → Key) (r : Row) (d : ℕ) : Tickets :=
  List.ofFn (fun i => rawTicket key (.tested r) (r.position i) (d * r.kind.arity * 3)) ++
    (List.ofFn (fun i : Fin r.kind.arity => i)).flatMap (fun i =>
      (Finset.univ : Finset (Partner (r.position i).2)).toList.flatMap (fun t =>
        repairAt key (r.position i).1 (r.position i).2 (d * r.kind.arity) t))

theorem rowChoices_ofFn {A : Type} (a : A) (p : Option (A × A)) :
    rowChoices (a, p) = List.ofFn (fun j : Fin 4 =>
      match p with | none => a | some (b, c) => ![a, a, b, c] j) := by
  cases p with
  | none => simp [rowChoices, List.ofFn_succ]
  | some r =>
    obtain ⟨b, c⟩ := r
    rfl

theorem rowChoices_map {A B : Type} (f : A → B) (a : A) (p : Option (A × A)) :
    rowChoices (f a, p.map (Prod.map f f)) = (rowChoices (a, p)).map f := by
  cases p <;> rfl


end Papers.LowTotalDegree.ProjectionPCPShortNativeConstraintExact
