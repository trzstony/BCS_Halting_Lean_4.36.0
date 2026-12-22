module

public import Papers.LowTotalDegree.BCSHalting.PrecisionReplayedBinaryPair
import Mathlib.Tactic

/-! Representatives for the two-root binary transport obtained directly
from the same selected polar table. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionSelectedBinaryTransport

open Turing Filter Matrix MatrixMachineWitness CorrectedCodeMatrixAction
open PrecisionSelectedKills PrecisionCountersequence PrecisionKilledComponent
open PrecisionFiniteCompiler PrecisionTableAction PrecisionCircuitAction
open PrecisionRoundedGateReplay PrecisionReplayedComponent PrecisionReplayedBinaryPair
open FiniteMatrixSpecialization BinaryLinearElementary
open CenterSignRounding CornerBasisTransfer TracialUnitaryQuotient

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
variable {n : ℕ} {h : Bounds n} {M₀ : TM0.Machine Γ Λ}
variable (a : ℕ → Counterexample n h M₀) (Ω : Ultrafilter ℕ)
variable {J Y : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (A₀ : ∀ i, Atoms (J i) (Fin (N a i))) (s : (i : ℕ) → Y i → J i → Bool)
variable (C : Component a (Ω : Filter ℕ) A₀ s)

local notation "d" => dims a Ω A₀ s C
local notation "l" => (Ω : Filter ℕ)
local notation "Idx" => Fin (n + 1 + 3)
local notation "S₀" => S (Ω : Filter ℕ) (f a) w

local instance : CharP S₀ 2 :=
  PrecisionGermCharacteristic.subring_charP l S₀

local instance : CharP (gateRing (Ω : Filter ℕ) (tiles a)) 2 :=
  PrecisionGermCharacteristic.subring_charP l (gateRing l (tiles a))

def readRaw := read n (f a) w (k a) d
  (fun j t => cornerUnitary (C.coords j) (C.polar j t))

def selectedTransport {i j : Idx} (hij : i ≠ j) : Seqs d := fun k =>
  readRaw a Ω A₀ s C k (transvectionUnit i j hij (1 : MatrixMachineWitness.A)) *
    readRaw a Ω A₀ s C k (transvectionUnit j i hij.symm (1 : MatrixMachineWitness.A))

set_option maxHeartbeats 2300000 in
-- Reduce both selected unitary factors to the corresponding constant elementary roots.
theorem selectedTransport_lift {i j : Idx} (hij : i ≠ j) :
    q l d (selectedTransport a Ω A₀ s C hij) =
      groupAction a Ω A₀ s C (binaryGL (toOther hij)) := by
  let U : Seqs d := fun k =>
    readRaw a Ω A₀ s C k (transvectionUnit i j hij (1 : MatrixMachineWitness.A))
  let V : Seqs d := fun k =>
    readRaw a Ω A₀ s C k (transvectionUnit j i hij.symm (1 : MatrixMachineWitness.A))
  let ρ := manuscriptAction l d S₀ C.action
  have hU : q l d U = ρ (root i j hij 1) := by
    exact root_lift l d S₀ (readRaw a Ω A₀ s C) C.action C.germRep C.rep_exact C.action_exact
      hij 1 (fun _ => 1) rfl
  have hV : q l d V = ρ (root j i hij.symm 1) := by
    exact root_lift l d S₀ (readRaw a Ω A₀ s C) C.action C.germRep C.rep_exact C.action_exact
      hij.symm 1 (fun _ => 1) rfl
  change q l d (U * V) = ρ (binaryGL (toOther hij))
  rw [map_mul, hU, hV, toOther]
  simp only [map_mul, TracialBLRModule.binaryGL_transvection, map_one]

end Papers.LowTotalDegree.BCSHalting.PrecisionSelectedBinaryTransport
