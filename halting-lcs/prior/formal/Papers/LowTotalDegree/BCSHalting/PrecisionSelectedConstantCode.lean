module

public import Papers.LowTotalDegree.BCSHalting.PrecisionConstantBLRSpec
public import Papers.LowTotalDegree.BCSHalting.PrecisionSelectedFixedSign
public import Papers.LowTotalDegree.BCSHalting.PrecisionBinaryConstantInclusion
import Mathlib.Tactic

/-! Specialize the constant-to-germ BLR code upgrade to the actual
selected corner. Only the original constant action supplies the BLR
angle and ergodicity used to build the finite-list specification. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionSelectedConstantCode

open Turing Filter Matrix MatrixMachineWitness CorrectedCodeMatrixAction
open PrecisionSelectedKills PrecisionCountersequence PrecisionKilledComponent
open PrecisionColumnGerm PrecisionFiniteCompiler PrecisionColumnCoefficientTransfer
open PrecisionRoundedGateReplay PrecisionReplayConstantColumn PrecisionBinaryConstantInclusion
open PrecisionConstantBLRSpec PrecisionSelectedFixedSign
open CenterSignRounding UniformWordProjections
open TracialCenterInvariantL2 TracialBLRModule TracialFiniteCodeLists TracialBinaryOrbit
open BinaryCoordinateStabilizer BinaryAdaptedCoordinates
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
local notation "B" => gateRing (Ω : Filter ℕ) (tiles a)
local notation "d" => PrecisionColumnGerm.dim a (Ω : Filter ℕ) A₀ s C
local notation "Idx" => Fin (n + 1 + 3)
local notation "φg" => actionOnGerms a Ω A₀ s C
local notation "ψg" => constantInclusion a Ω
local notation "φc" => MonoidHom.comp (actionOnGerms a Ω A₀ s C) (constantInclusion a Ω)

local instance : CharP B 2 :=
  PrecisionGermCharacteristic.subring_charP l B

local notation "bp[" Z "," hPres "]" => constant_preserves
  (PrecisionColumnGerm.dim a (Ω : Filter ℕ) A₀ s C) Ω Z
  (actionOnGerms a Ω A₀ s C) (constantInclusion a Ω) hPres

set_option maxHeartbeats 2400000 in
-- Transfer the fixed finite code and its selected representatives to the germ.
theorem exists_germ_spec_of_selected_constant_spec
    (Z : ∀ i, Atoms (H i) (Fin (d i))) (hPres : PreservesSigns d Ω Z φg)
    (hk : Tendsto (k a) l atTop)
    (hp : ∀ i, Partition (Q a A₀ s i)) (hn : ∀ i y, Q a A₀ s i y ≠ 0)
    (ρ : (i : ℕ) → Y i → ℝ) (hρ : LocalBound a A₀ s ρ)
    (hρ₀ : Tendsto (fun i => ρ i (C.y i)) l (𝓝 0))
    (hCard : 4 ≤ Fintype.card Idx)
    (D : Spec d Ω Z (Code d Ω Z φc bp[Z,hPres] hCard))
    (hD : D.code = signCode d Ω Z φc bp[Z,hPres] hCard 0) :
    ∃ E : Spec d Ω Z (Code d Ω Z φg hPres hCard),
      E.code = signCode d Ω Z φg hPres hCard 0 := by
  have hGL (M : (Matrix Idx Idx (ZMod 2))ˣ) :
      ψg (BinaryLinearElementary.binaryGL M) = BinaryLinearElementary.binaryGL M :=
    includeConstant_binaryGL l (tiles a) M
  have hDown := map_fixed_column_le l (tiles a) Idx 0
  have hUp (z : Signs d Ω Z)
      (hf : Fixed d Ω Z φc (Pi.single (0 : Idx) (1 : ZMod 2)) z) :
      Fixed d Ω Z φg (Pi.single (0 : Idx) (1 : ZMod 2)) z := by
    apply fixed_of_selected_letter_invariance a Ω A₀ s C hk hp hn ρ hρ hρ₀ Z hPres z
    intro t
    have ht : (columnGenerator n t).val ∈
        BinarySpanAngle.spanStabilizer (A := MatrixMachineWitness.A)
          (BinaryBLRRows.line (Pi.single (0 : Idx) (1 : ZMod 2))) := by
      rw [line_fixColumn]
      exact (columnGenerator n t).property
    exact hf _ ht
  exact ⟨lift_spec d Ω Z φg ψg hPres hCard 0 D hD hGL hDown hUp, rfl⟩

end Papers.LowTotalDegree.BCSHalting.PrecisionSelectedConstantCode
