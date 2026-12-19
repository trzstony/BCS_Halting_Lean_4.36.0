module

public import Papers.LowTotalDegree.BCSHalting.PrecisionColumnCoefficientTransfer
public import Papers.LowTotalDegree.BCSHalting.PrecisionReplayedComponent
import Mathlib.Tactic

/-! The single matrix-indexed table of the chosen component replays any
representative of a coefficient germ, including the four input relators. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionSelectedComponentRead

open Turing Filter Matrix MatrixMachineWitness MatrixGroupGeneration
open PrecisionFiniteCompiler PrecisionCountersequence PrecisionSelectedKills
open PrecisionKilledComponent PrecisionTableAction PrecisionCircuitAction PrecisionGermGates
open CenterSignRounding CornerBasisTransfer CornerWordTransport
open PrecisionRoundedGateReplay PrecisionColumnCoefficientTransfer
open CorrectedCodeMatrixAction FiniteMatrixSpecialization
open PrecisionCompilerGermAction PrecisionFiniteCircuitGerms MatrixMachineSubgroups
open FiniteGateActionLaws FiniteModuleExtraction
open HaltingGroupWitness (value)

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
variable {n : ℕ} {h : Bounds n} {M₀ : TM0.Machine Γ Λ}
variable (a : ℕ → Counterexample n h M₀) (Ω : Ultrafilter ℕ)
variable {J Y : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (N a i))) (s : (i : ℕ) → Y i → J i → Bool)
variable (C : Component a (Ω : Filter ℕ) Z s)

local notation "l" => (Ω : Filter ℕ)
local notation "d" => PrecisionColumnGerm.dim a l Z s C
local notation "B" => gateRing l (tiles a)
local notation "Idx" => Fin (n + 1 + 3)

def readComponent (i : ℕ) (x : UnitsTop (n + 1)) :
    unitary (Matrix (Fin (d i)) (Fin (d i)) ℂ) :=
  read n (f a) w (k a) d (fun j t => cornerUnitary (C.coords j) (C.polar j t)) i x

theorem read_by_token (i : ℕ) (g : UnitsTop (n + 1)) (t : Token n (f a) w (k a) i)
    (ht : value (pValue (n + 1)) t.val = topEmbed (n + 1) g) :
    readComponent a Ω Z s C i g = cornerUnitary (C.coords i) (C.polar i t) :=
  read_of_word n (f a) w (k a) d _ i g t ht

theorem root_any_coefficients {i j : Idx} (hij : i ≠ j)
    (b : B) (x : ℕ → MatrixMachineWitness.A)
    (hx : (x : Germ l MatrixMachineWitness.A) = b.val) :
    actionOnGerms a Ω Z s C (root i j hij b) =
      TracialUnitaryQuotient.q l d
        (fun k => readComponent a Ω Z s C k (transvectionUnit i j hij (x k))) :=
  (root_lift l d B (readComponent a Ω Z s C) C.action C.germRep C.rep_exact
    C.action_exact hij b x hx).symm

theorem equation_roots_trivial (j : Fin 4) :
    actionOnGerms a Ω Z s C
      (root (PrecisionReplayedComponent.row n) (PrecisionReplayedComponent.col n)
        (killIndex (n + 1)).property
        (gateRingEmbedding (tiles a) l (gateGerm l (tiles a) (equationGate (tiles a) j)))) = 1 := by
  exact (manuscriptAction_root (I := Idx) (R := MatrixMachineWitness.A) l d B C.action
    (killIndex (n + 1)).property
    (gateRingEmbedding (tiles a) l (gateGerm l (tiles a) (equationGate (tiles a) j)))).trans
      (PrecisionReplayedComponent.selected_kill a Ω Z s C j)

end Papers.LowTotalDegree.BCSHalting.PrecisionSelectedComponentRead
