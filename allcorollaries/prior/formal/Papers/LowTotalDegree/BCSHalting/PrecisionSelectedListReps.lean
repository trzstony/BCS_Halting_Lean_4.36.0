module

public import Papers.LowTotalDegree.BCSHalting.PrecisionSelectedListSpec
import Mathlib.Tactic

/-! Representatives for the constant-code list. The fixed alphabet is
read from its literal selected table tokens. The three fixed binary
orbits may use any coordinate unitary representatives of the same
quotient actions, as allowed by the finite sign limit theorem. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionSelectedListReps

open Turing Filter Matrix MatrixMachineWitness
open PrecisionSelectedKills PrecisionCountersequence PrecisionKilledComponent
open PrecisionColumnGerm PrecisionColumnLocal PrecisionFiniteCompiler
open PrecisionColumnCoefficientTransfer
open PrecisionRoundedGateReplay PrecisionReplayConstantColumn
open CenterSignRounding CornerBasisTransfer
open TracialUnitaryQuotient TracialFiniteCodeDefect TracialBinaryOrbit TracialBLRModule
open BinaryAdaptedCoordinates BinaryLinearElementary
open EJPOneProjection MatrixSOSKazhdanInputs

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
variable {n : ℕ} {h : Bounds n} {M₀ : TM0.Machine Γ Λ}
variable (a : ℕ → Counterexample n h M₀) (Ω : Ultrafilter ℕ)
variable {J Y : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (A₀ : ∀ i, Atoms (J i) (Fin (N a i))) (s : (i : ℕ) → Y i → J i → Bool)
variable (C : Component a (Ω : Filter ℕ) A₀ s)

local notation "l" => (Ω : Filter ℕ)
local notation "d" => PrecisionColumnGerm.dim a (Ω : Filter ℕ) A₀ s C
local notation "Idx" => Fin (n + 1 + 3)
local notation "φc" => MonoidHom.comp (actionOnGerms a Ω A₀ s C) (constantInclusion a Ω)
local notation "e₀" => (Pi.single (0 : Idx) (1 : ZMod 2) : Columns (I := Idx))

theorem q_surjective : Function.Surjective (q l d) :=
  QuotientGroup.mk_surjective

set_option maxHeartbeats 1800000 in
-- Elaborate the dependent finite-list representative family in the selected corner.
def selectedReps (b : Columns (I := Idx)) (hB : b ≠ 0) (hSum : e₀ + b ≠ 0) :
    Reps d Ω (L := POneLetter (n + 1)) φc := by
  let orb : Fin 3 → CorrectedCodeMatrixAction.elementary Idx MatrixMachineWitness.A :=
    ![binaryGL (columnMatrix (basis_ne_zero (0 : Idx)) e₀ (basis_ne_zero 0)),
    binaryGL (columnMatrix (basis_ne_zero (0 : Idx)) b hB),
    binaryGL (columnMatrix (basis_ne_zero (0 : Idx)) (e₀ + b) hSum)]
  let v (j : Fin 3) := (q_surjective a Ω A₀ s C (φc (orb j))).choose
  refine ⟨fun t => (columnGenerator n t).val, orb,
    fun t i => cornerUnitary (C.coords i) (C.polar i (fixedToken n (k a i) (f a i) (w i) t)),
    v, ?_, fun j => (q_surjective a Ω A₀ s C (φc (orb j))).choose_spec⟩
  intro t
  have h₀ := fixedRoot_eq a l A₀ s C t
  have h₁ := congrArg C.action (includeConstant_columnGenerator l (tiles a) n t)
  exact h₀.symm.trans h₁.symm

theorem selectedReps_generator (b : Columns (I := Idx)) (hB : b ≠ 0) (hSum : e₀ + b ≠ 0)
    (t : POneLetter (n + 1)) :
    (selectedReps a Ω A₀ s C b hB hSum).generator t = (columnGenerator n t).val := rfl

theorem selectedReps_orbit (b : Columns (I := Idx)) (hB : b ≠ 0) (hSum : e₀ + b ≠ 0) :
    let R := selectedReps a Ω A₀ s C b hB hSum
    R.orbitWord 0 = binaryGL (columnMatrix (basis_ne_zero (0 : Idx)) e₀ (basis_ne_zero 0)) ∧
    R.orbitWord 1 = binaryGL (columnMatrix (basis_ne_zero (0 : Idx)) b hB) ∧
    R.orbitWord 2 = binaryGL (columnMatrix (basis_ne_zero (0 : Idx)) (e₀ + b) hSum) :=
  ⟨rfl, rfl, rfl⟩

end Papers.LowTotalDegree.BCSHalting.PrecisionSelectedListReps
