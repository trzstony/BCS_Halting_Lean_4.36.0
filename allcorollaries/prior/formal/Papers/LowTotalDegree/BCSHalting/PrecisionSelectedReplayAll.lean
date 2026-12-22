module

public import Papers.LowTotalDegree.BCSHalting.PrecisionSelectedListSpec
public import Papers.LowTotalDegree.BCSHalting.PrecisionSelectedBinaryTransport
public import Papers.LowTotalDegree.BCSHalting.SmallComplementSpanAngle
import Mathlib.Tactic

/-! Assemble the actual selected countersequence contradiction from
center preservation/ergodicity, the constant alphabet's finite lifts,
and the exact selected covariance identities. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionSelectedReplayAll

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

theorem row_zero (n : ℕ) : row n = 0 := Fin.ext rfl

set_option maxHeartbeats 3700000 in
-- Replay the corrected finite code through the selected germ action.
theorem impossible_of_selected_data
    (Z : ∀ i, Atoms (H i) (Fin (d i))) (hPres : PreservesSigns d Ω Z φg)
    (hΩ : l ≤ atTop) (hk : Tendsto (k a) l atTop)
    (hp : ∀ i, Partition (Q a A₀ s i)) (hn : ∀ i y, Q a A₀ s i y ≠ 0)
    (ρ : (i : ℕ) → Y i → ℝ) (hρ : LocalBound a A₀ s ρ)
    (hρ₀ : Tendsto (fun i => ρ i (C.y i)) l (𝓝 0))
    (hr : 10 ^ (12 : ℕ) ≤ Fintype.card Idx)
    (hErg : centerSpace d Ω Z ⊓ fixed (tracialIso d Ω φc) ⊤ ≤ ℂ ∙ coeL2 d Ω 1)
    (R₀ : Reps d Ω (L := POneLetter (n + 1)) φc)
    (hGen : ∀ t, R₀.generator t = (columnGenerator n t).val)
    (hOrbit : R₀.orbitWord 0 =
      binaryGL (columnMatrix (basis_ne_zero (0 : Idx)) e[0] (basis_ne_zero 0)) ∧
      R₀.orbitWord 1 =
        binaryGL (columnMatrix (basis_ne_zero (0 : Idx)) e[col n] (basis_ne_zero _)) ∧
      ∃ hSum : e[0] + e[col n] ≠ 0,
        R₀.orbitWord 2 = binaryGL (columnMatrix (basis_ne_zero (0 : Idx)) (e[0] + e[col n]) hSum))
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
  let i := row n
  let j := col n
  have hij : i ≠ j := (killIndex (n + 1)).property
  have h0 : i = 0 := row_zero n
  have hind := independent_basis_pair hij
  have hind₀ : LinearIndependent (ZMod 2) ![e[0], e[j]] := h0 ▸ hind
  have hn₀ : e[0] ≠ e[j] := by
    intro h₀
    have hn : (0 : Idx) ≠ j := h0 ▸ hij
    have hz : (1 : ZMod 2) = 0 := by
      simpa only [Pi.single_eq_same, Pi.single_eq_of_ne hn] using congrFun h₀ 0
    exact one_ne_zero hz
  obtain ⟨hOrbit0, hOrbit1, hSum, hOrbit2⟩ := hOrbit
  have hAngle : Angle d Ω φc := SmallComplementSpanAngle.free_tracial_angle d Ω φc hr
  obtain ⟨D, hD⟩ := exists_selected_list_spec a Ω A₀ s C Z hPres hΩ hk hp hn ρ hρ hρ₀
    (coordinate_card n) hAngle hErg R₀ hGen e[j] hind₀ (basis_ne_zero _) hn₀ hSum
    ⟨hOrbit0, hOrbit1, hOrbit2⟩
  have hD' : D.code = signCode d Ω Z φg hPres (coordinate_card n) i := by rwa [h0]
  have hFixed₀ := PrecisionSelectedFixedSign.fixed_of_selected_letter_invariance a Ω A₀ s C
    hk hp hn ρ hρ hρ₀ Z hPres z₁ hFixedLetters
  have hFixed : Fixed d Ω Z φg e[i] z₁ := by rwa [h0]
  have hTransport := selectedTransport_lift a Ω A₀ s C hij
  have hZ₂ := toOther_covariance d Ω Z φg hPres hij z₁ z₂ h01₀ h01₁ h10₀
  have hZsum := toSum_covariance d Ω Z φg hPres hij z₁ z₂ h10₀
  have hSq := TracialCenterSignModule.sign_square d l Z z₂.property
  exact impossible_of_selected_code a Ω A₀ s C Z hPres D hD' (toOther hij) (toSum hij)
    (toOther_basis hij) (toSum_basis hij) (selectedTransport a Ω A₀ s C hij) hTransport z₁ z₂
    hFixed hind hZ₂ hZsum hSq hMark

end Papers.LowTotalDegree.BCSHalting.PrecisionSelectedReplayAll
