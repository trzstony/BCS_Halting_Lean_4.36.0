module

public import Papers.LowTotalDegree.BCSHalting.PrecisionRoundedGateFinal
public import Papers.LowTotalDegree.BCSHalting.PrecisionKilledComponent
import Mathlib.Tactic

/-! Instantiate finite circuit replay in an actual selected precision
component of the machine's nonhalting countersequence. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionReplayedComponent

open Turing Filter Matrix MatrixMachineWitness MatrixGroupGeneration
open PrecisionFiniteCompiler PrecisionCountersequence PrecisionSelectedKills
open PrecisionKilledComponent PrecisionTableAction PrecisionCircuitAction
open CenterSignRounding CornerBasisTransfer TracialUnitaryQuotient
open PrecisionRoundedGateReplay PrecisionRoundedGateFinal PrecisionConstantGerm
open PrecisionFiniteCircuitGerms FiniteGateActionLaws FiniteModuleExtraction
open BinaryLinearElementary BinarySpanTransport BinaryAdaptedCoordinates
open TracialCenterInvariantL2 TracialBLRModule TracialBinaryOrbit
open TracialInvariantSignCorrection TracialFiniteCodeLists

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
variable {n : ℕ} {h : Bounds n} {M₀ : TM0.Machine Γ Λ}
variable (a : ℕ → Counterexample n h M₀) (Ω : Ultrafilter ℕ)
variable {J Y : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (A₀ : ∀ i, Atoms (J i) (Fin (N a i))) (s : (i : ℕ) → Y i → J i → Bool)
variable (C : Component a (Ω : Filter ℕ) A₀ s)

abbrev tiles := fun k => TableauPeriodicRules.compile M₀ (a k).input
abbrev dims := fun k => rank (C.coords k)
abbrev row (n : ℕ) := (killIndex (n + 1)).val.1
abbrev col (n : ℕ) := (killIndex (n + 1)).val.2
theorem coordinate_card (n : ℕ) : 4 ≤ Fintype.card (Fin (n + 1 + 3)) := by
  rw [Fintype.card_fin]
  omega

local notation "B" => gateRing (Ω : Filter ℕ) (tiles a)
local notation "Idx" => Fin (n + 1 + 3)
local notation "d" => dims a Ω A₀ s C
local notation "ρ" => C.action
local notation "e[" i "]" => (Pi.single i (1 : ZMod 2) : Columns (I := Idx))

local instance : CharP B 2 :=
  PrecisionGermCharacteristic.subring_charP (Ω : Filter ℕ) B

def groupAction := manuscriptAction (Ω : Filter ℕ) d B ρ

theorem selected_kill (z : Fin 4) :
    ρ (ElementaryGermAction.root (Ω : Filter ℕ) B
      (killIndex (n + 1), gateRingEmbedding (tiles a) Ω (gateGerm Ω (tiles a)
        (equationGate (tiles a) z)))) = 1 := by
  rw [equationGate_coe]
  exact C.kills z

set_option maxHeartbeats 4200000 in
-- The actual counterexample inputs are all nonhalting; extracted periodicity is impossible.
theorem impossible_of_selected_code
    {H : ℕ → Type} [∀ k, Fintype (H k)] [∀ k, DecidableEq (H k)]
    (Z : ∀ k, Atoms (H k) (Fin (d k)))
    (hPres : PreservesSigns d Ω Z (groupAction a Ω A₀ s C))
    (D : Spec d Ω Z (Code d Ω Z (groupAction a Ω A₀ s C) hPres (coordinate_card n)))
    (hCode : D.code = signCode d Ω Z (groupAction a Ω A₀ s C) hPres (coordinate_card n) (row n))
    (Q Qsum : (Matrix Idx Idx (ZMod 2))ˣ) (hQ : linearOfUnit Q e[row n] = e[col n])
    (hSum : linearOfUnit Qsum e[row n] = e[row n] + e[col n])
    (transport : Seqs d)
    (hTransport : TracialUnitaryQuotient.q Ω d transport =
      groupAction a Ω A₀ s C (binaryGL Q))
    (z₁ z₂ : Signs d Ω Z)
    (hFixed : Fixed d Ω Z (groupAction a Ω A₀ s C) e[row n] z₁)
    (hIndep : LinearIndependent (ZMod 2) ![e[row n], e[col n]])
    (hZ₂ : conjugateSign d Ω Z (groupAction a Ω A₀ s C) hPres (binaryGL Q) z₁ = z₂)
    (hZsum : conjugateSign d Ω Z (groupAction a Ω A₀ s C) hPres (binaryGL Qsum) z₁ = z₁ * z₂)
    (hSq : z₂.val * z₂.val = 1)
    (hMark : let u := ρ (ElementaryGermAction.root (Ω : Filter ℕ) (S (Ω : Filter ℕ) (f a) w)
      (killIndex (n + 1), constantCoeff (Ω : Filter ℕ) (f a) w
        FourRelatorCompiler.witness.polynomial))
      u * z₂.val * u⁻¹ * z₂.val ≠ 1) :
    False := by
  have hd : ∀ᶠ k in (Ω : Filter ℕ), 0 < d k := Eventually.of_forall fun k => by
    let _ := (C.coords k).nonempty
    exact Fintype.card_pos
  let φ := groupAction a Ω A₀ s C
  have hZero := zero_defect_of_covariance Ω (tiles a) d Z φ hPres z₁ z₂ hFixed
    Q Qsum hQ hSum hZ₂ hZsum
  obtain ⟨c, _, hz₂⟩ := exists_detecting_codeword Ω (tiles a) d Z φ hPres
    (coordinate_card n) hd z₁ z₂ hFixed hIndep hZero Q hQ hZ₂
  let b := gateRingEmbedding (tiles a) Ω (gateGerm Ω (tiles a) (witnessGate (tiles a)))
  let r := CorrectedCodeMatrixAction.root (row n) (col n) (killIndex (n + 1)).property b
  let u := φ r
  have hu : u = ρ (ElementaryGermAction.root (Ω : Filter ℕ) (S (Ω : Filter ℕ) (f a) w)
      (killIndex (n + 1), b)) := by
    apply manuscriptAction_root
  let uMark (x : S (Ω : Filter ℕ) (f a) w) :=
    ρ (ElementaryGermAction.root (Ω : Filter ℕ) (S (Ω : Filter ℕ) (f a) w)
      (killIndex (n + 1), x))
  let v := uMark (constantCoeff (Ω : Filter ℕ) (f a) w FourRelatorCompiler.witness.polynomial)
  have hb : (b : S (Ω : Filter ℕ) (f a) w) =
      constantCoeff (Ω : Filter ℕ) (f a) w FourRelatorCompiler.witness.polynomial :=
    witnessGate_coe Ω (tiles a)
  have huv : u = v := hu.trans (congrArg uMark hb)
  let w₀ : Signs d Ω Z := z₂⁻¹ * conjugateSign d Ω Z φ hPres r z₂
  have he : w₀.val = z₂.val⁻¹ * (u * z₂.val * u⁻¹) := rfl
  have hw : w₀.val ≠ 1 := by
    rw [he]
    intro h₀
    have hz : u * z₂.val * u⁻¹ = z₂.val := (inv_mul_eq_one.mp h₀).symm
    apply hMark
    change v * z₂.val * v⁻¹ * z₂.val = 1
    rw [← huv, hz, hSq]
  let readRaw := read n (f a) w (k a) d (fun j t => cornerUnitary (C.coords j) (C.polar j t))
  have hp : ∀ᶠ k in (Ω : Filter ℕ), Wang.HasDoublyPeriodicTiling (tiles a k) := by
    apply eventually_periodic_of_replayed_gates Ω (tiles a) d Z readRaw ρ C.germRep
      C.rep_exact C.action_exact hPres (coordinate_card n) hd (killIndex (n + 1)).property
      D hCode Q hQ transport hTransport (selected_kill a Ω A₀ s C) c z₂ w₀ hz₂ hw
    change uMark b * z₂.val * (uMark b)⁻¹ = z₂.val * w₀.val
    change u = uMark b at hu
    rw [← hu, he, mul_inv_cancel_left]
  obtain ⟨j, hj⟩ := hp.exists
  exact (a j).nonhalting ((TableauPeriodicCompiler.compile_periodic_iff_halts M₀ (a j).input).mp hj)

end Papers.LowTotalDegree.BCSHalting.PrecisionReplayedComponent
