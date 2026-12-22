module

public import Papers.LowTotalDegree.BCSHalting.PrecisionSelectedReplayAll
public import Papers.LowTotalDegree.BCSHalting.PrecisionSelectedListReps
import Mathlib.Tactic

/-! Remove the finite-lift bookkeeping from the selected countersequence contradiction. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionSelectedReplay

open Turing Filter Matrix MatrixMachineWitness CorrectedCodeMatrixAction
open PrecisionSelectedKills PrecisionCountersequence PrecisionKilledComponent
open PrecisionColumnGerm PrecisionFiniteCompiler PrecisionColumnCoefficientTransfer
open PrecisionRoundedGateReplay PrecisionConstantBLRSpec PrecisionSelectedListSpec
open PrecisionReplayedBinaryPair PrecisionSelectedBinaryTransport
open PrecisionReplayedComponent (row col coordinate_card impossible_of_selected_code)
open CenterSignRounding UniformWordProjections
open TracialCenterInvariantL2 TracialBLRModule TracialBinaryOrbit TracialInvariantSignCorrection
open BinaryCoordinateStabilizer BinaryAdaptedCoordinates BinaryLinearElementary
open TracialHilbertAction TracialBinaryRows TracialFiniteCodeDefect
open HilbertSubgroupProjection PrecisionConstantGerm
open EJPOneProjection MatrixSOSKazhdanInputs
open PrecisionSelectedReplayAll PrecisionSelectedListReps
open scoped Topology

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
variable {n : ℕ} {h : Bounds n} {M₀ : TM0.Machine Γ Λ}
variable (a : ℕ → Counterexample n h M₀) (Ω : Ultrafilter ℕ)
variable {J Y H : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  [∀ i, Fintype (Y i)] [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable (A₀ : ∀ i, Atoms (J i) (Fin (N a i))) (s : (i : ℕ) → Y i → J i → Bool)
variable (C : Component a (Ω : Filter ℕ) A₀ s)

local notation "l" => (Ω : Filter ℕ)
local notation "d" => PrecisionColumnGerm.dim a (Ω : Filter ℕ) A₀ s C
local notation "Idx" => Fin (n + 1 + 3)
local notation "φg" => actionOnGerms a Ω A₀ s C
local notation "ψg" => constantInclusion a Ω
local notation "φc" => MonoidHom.comp (actionOnGerms a Ω A₀ s C) (constantInclusion a Ω)
local notation "e[" i "]" => (Pi.single i (1 : ZMod 2) : Columns (I := Idx))
local notation "P₀" => PrecisionCircuitAction.S (Ω : Filter ℕ) (f a) w

local instance : CharP P₀ 2 :=
  PrecisionGermCharacteristic.subring_charP l P₀

local instance : CharP (gateRing (Ω : Filter ℕ) (tiles a)) 2 :=
  PrecisionGermCharacteristic.subring_charP l (gateRing l (tiles a))

set_option maxHeartbeats 3000000 in
-- Extract the selected finite code before applying the germ replay contradiction.
theorem impossible_of_selected_center_and_signs
    (Z : ∀ i, Atoms (H i) (Fin (d i))) (hPres : PreservesSigns d Ω Z φg)
    (hΩ : l ≤ atTop) (hk : Tendsto (k a) l atTop)
    (hp : ∀ i, Partition (Q a A₀ s i)) (hn : ∀ i y, Q a A₀ s i y ≠ 0)
    (ρ : (i : ℕ) → Y i → ℝ) (hρ : LocalBound a A₀ s ρ)
    (hρ₀ : Tendsto (fun i => ρ i (C.y i)) l (𝓝 0))
    (hr : 10 ^ (12 : ℕ) ≤ Fintype.card Idx)
    (hErg : centerSpace d Ω Z ⊓ fixed (tracialIso d Ω φc) ⊤ ≤ ℂ ∙ coeL2 d Ω 1)
    (z₁ z₂ : Signs d Ω Z)
    (hFixedLetters : ∀ t : POneLetter (n + 1),
      φg (ψg (columnGenerator n t).val) * z₁.val * (φg (ψg (columnGenerator n t).val))⁻¹ = z₁.val)
    (h01₀ : conjugateSign d Ω Z φg hPres
      (root (row n) (col n) (killIndex (n + 1)).property 1) z₁ = z₁)
    (h01₁ : conjugateSign d Ω Z φg hPres
      (root (row n) (col n) (killIndex (n + 1)).property 1) z₂ = z₂ * z₁)
    (h10₀ : conjugateSign d Ω Z φg hPres
      (root (col n) (row n) (killIndex (n + 1)).property.symm 1) z₁ = z₁ * z₂)
    (hMark : let u := C.action (ElementaryGermAction.root l P₀
      (killIndex (n + 1), constantCoeff l (f a) w FourRelatorCompiler.witness.polynomial))
      u * z₂.val * u⁻¹ * z₂.val ≠ 1) :
    False := by
  have h0 : (0 : Idx) ≠ col n := row_zero n ▸ (killIndex (n + 1)).property
  have hB : e[col n] ≠ 0 := basis_ne_zero _
  have hSum : e[0] + e[col n] ≠ 0 := by
    intro h
    have h' : (1 : ZMod 2) = 0 := by
      simpa only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h0, add_zero, Pi.zero_apply]
        using congrFun h 0
    exact one_ne_zero h'
  let R₀ := selectedReps a Ω A₀ s C e[col n] hB hSum
  have hGen := selectedReps_generator a Ω A₀ s C e[col n] hB hSum
  obtain ⟨hOrbit₀, hOrbit₁, hOrbit₂⟩ := selectedReps_orbit a Ω A₀ s C e[col n] hB hSum
  exact impossible_of_selected_data a Ω A₀ s C Z hPres hΩ hk hp hn ρ hρ hρ₀ hr hErg R₀ hGen
    ⟨hOrbit₀, hOrbit₁, hSum, hOrbit₂⟩ z₁ z₂ hFixedLetters h01₀ h01₁ h10₀ hMark

end Papers.LowTotalDegree.BCSHalting.PrecisionSelectedReplay
