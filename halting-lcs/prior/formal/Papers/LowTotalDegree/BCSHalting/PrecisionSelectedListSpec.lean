module

public import Papers.LowTotalDegree.BCSHalting.PrecisionSelectedConstantCode
public import Papers.LowTotalDegree.BCSHalting.TracialFixedColumnProjection
import Mathlib.Tactic

/-! Build the actual finite-list spec on the constant free-ring action,
then lift it to the full germ code. The spectral angle and ergodicity
are precisely those of the original free-ring action. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionSelectedListSpec

open Turing Filter Matrix MatrixMachineWitness CorrectedCodeMatrixAction
open PrecisionSelectedKills PrecisionCountersequence PrecisionKilledComponent
open PrecisionColumnGerm PrecisionFiniteCompiler PrecisionColumnCoefficientTransfer
open PrecisionRoundedGateReplay PrecisionConstantBLRSpec PrecisionSelectedConstantCode
open CenterSignRounding UniformWordProjections
open TracialCenterInvariantL2 TracialBLRModule TracialFiniteCodeLists TracialBinaryOrbit
open BinaryCoordinateStabilizer BinaryAdaptedCoordinates BinaryLinearElementary
open TracialHilbertAction TracialBinaryRows
open TracialFiniteCodeDefect TracialConcreteListSpec TracialFixedColumnProjection
open HilbertSubgroupProjection
open EJPOneProjection EJPrecisionBounds MatrixSOSKazhdanInputs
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
local notation "e₀" => (Pi.single (0 : Idx) (1 : ZMod 2) : Columns (I := Idx))

local instance : CharP B 2 :=
  PrecisionGermCharacteristic.subring_charP l B

local notation "bp[" Z "," hPres "]" => constant_preserves
  (PrecisionColumnGerm.dim a (Ω : Filter ℕ) A₀ s C) Ω Z
  (actionOnGerms a Ω A₀ s C) (constantInclusion a Ω) hPres

set_option maxHeartbeats 3200000 in
-- Keep the same finite-list representatives through the corrected sign comparisons.
theorem exists_selected_list_spec
    (Z : ∀ i, Atoms (H i) (Fin (d i))) (hPres : PreservesSigns d Ω Z φg)
    (hΩ : l ≤ atTop) (hk : Tendsto (k a) l atTop)
    (hp : ∀ i, Partition (Q a A₀ s i)) (hn : ∀ i y, Q a A₀ s i y ≠ 0)
    (ρ : (i : ℕ) → Y i → ℝ) (hρ : LocalBound a A₀ s ρ)
    (hρ₀ : Tendsto (fun i => ρ i (C.y i)) l (𝓝 0))
    (hCard : 4 ≤ Fintype.card Idx) (hAngle : Angle d Ω φc)
    (hErg : centerSpace d Ω Z ⊓ fixed (tracialIso d Ω φc) ⊤ ≤ ℂ ∙ coeL2 d Ω 1)
    (R₀ : Reps d Ω (L := POneLetter (n + 1)) φc)
    (hGen : ∀ t, R₀.generator t = (columnGenerator n t).val)
    (b : Columns (I := Idx)) (hAB : LinearIndependent (ZMod 2) ![e₀, b])
    (hB : b ≠ 0) (hDistinct : e₀ ≠ b) (hSum : e₀ + b ≠ 0)
    (hOrbit : R₀.orbitWord 0 =
      binaryGL (columnMatrix (basis_ne_zero (0 : Idx)) e₀ (basis_ne_zero 0)) ∧
      R₀.orbitWord 1 = binaryGL (columnMatrix (basis_ne_zero (0 : Idx)) b hB) ∧
      R₀.orbitWord 2 = binaryGL (columnMatrix (basis_ne_zero (0 : Idx)) (e₀ + b) hSum)) :
    ∃ E : Spec d Ω Z (Code d Ω Z φg hPres hCard),
      E.code = signCode d Ω Z φg hPres hCard 0 := by
  let κ := 4 * (pOneFactor n : ℝ) ^ 2
  have hκ : 0 ≤ κ := by dsimp [κ]; positivity
  have hd : ∀ᶠ i in l, 0 < d i := Eventually.of_forall fun i => by
    let _ := (C.coords i).nonempty
    exact Fintype.card_pos
  let P := BinarySpanAngle.spanStabilizer (A := MatrixMachineWitness.A) (BinaryBLRRows.line e₀)
  have hP : P = ColumnZero n := line_fixColumn 0
  have hGen' (t : POneLetter (n + 1)) : R₀.generator t ∈ P := by
    rw [hGen, hP]
    exact (columnGenerator n t).property
  have hProj (z : Signs d Ω Z) :
      ‖signVector d Ω Z z - expectation (tracialIso d Ω φc) P (signVector d Ω Z z)‖ ^ 2 ≤
        κ * eta Z R₀ bp[Z,hPres] z := by
    have he (t : POneLetter (n + 1)) := eta_upper Z R₀ bp[Z,hPres] z t
    have h := projected_sign_sq_bound_of_POne d Ω Z φc n (MonoidHom.id _) bp[Z,hPres] z
      (fun t => by simpa only [hGen, MonoidHom.id_apply] using he t) (eta_nonneg Z R₀ bp[Z,hPres] z)
    simpa only [hP, Subgroup.map_id] using h
  let D := listSpec d Ω Z φc bp[Z,hPres] hCard R₀ hΩ hAngle hErg hd 0 b hAB hB hDistinct hSum
    hGen' hOrbit κ hκ hProj
  exact exists_germ_spec_of_selected_constant_spec a Ω A₀ s C Z hPres hk hp hn
    ρ hρ hρ₀ hCard D rfl

end Papers.LowTotalDegree.BCSHalting.PrecisionSelectedListSpec
