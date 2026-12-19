module

public import Papers.LowTotalDegree.BCSHalting.PrecisionSelectedComplexCenter
public import Papers.LowTotalDegree.BCSHalting.PrecisionSelectedSignBundle
public import Papers.LowTotalDegree.BCSHalting.PrecisionSelectedComponentRead
public import Papers.LowTotalDegree.BCSHalting.CenterRankClassCoordinateAlgebra
import Mathlib.Tactic

/-! The literal component conditions on the single selected coordinate
cut: the whole complex center, every germ root, full binary covariance,
all element transfer, and nontrivial marked action. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionStandaloneComponent

open Turing Filter Matrix Finset MatrixMachineWitness MatrixGroupGeneration
open PrecisionFiniteCompiler PrecisionCountersequence PrecisionSelectedKills
open PrecisionKilledComponent
open PrecisionActualComponentSigns PrecisionActualSignCovariance PrecisionSelectedRankSigns
open PrecisionSelectedCenterErgodicity PrecisionColumnCoefficientTransfer
open PrecisionHSelected PrecisionHRootConjugation PrecisionSelectedRelativeModel
open PrecisionHNormalization PrecisionSelectedComplexCenter PrecisionSelectedSignBundle
open PrecisionSelectedComponentRead
open PrecisionReplayedComponent (row col)
open CenterRankClassInternal CenterMaskedInternalRankModel CenterMaskedRankModel
open CenterRankClassCoordinateAlgebra LocalCenterNormalizer CenterSignRounding CenterMarkovBoundary
open WeightedCutBoundary WeightedCutIteration WeightedCutGlobal WeightedAlmostErgodic
open TracialMatrixQuotient TracialQuotientAction TracialCenterInvariantL2 TracialCenterSignModule
open TracialCenterCodeSeparation TracialSelectedBinaryEquivariance TracialInvariantSignCorrection
open CorrectedCodeMatrixAction BinaryLinearElementary BinaryAdaptedCoordinates
open PrecisionCompilerGermAction
open PrecisionTableAction (Token)
open PrecisionFiniteCircuitGerms FiniteGateActionLaws PrecisionConstantGerm PrecisionCircuitAction
open FiniteModuleExtraction
open FiniteMatrixSpecialization UniformWordProjections CornerWordLocalEnvelope
open CornerBasisTransfer CornerWordTransport EJPOneProjection MatrixSOSKazhdanInputs
open CenterMarkovNormalized CornerSelectedCovariance
open scoped Topology Matrix.Norms.Frobenius

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
variable {n : ℕ} {h : Bounds n} {M₀ : TM0.Machine Γ Λ}
variable (a : ℕ → Counterexample n h M₀) (Ω : Ultrafilter ℕ)
variable {J Y : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (p r : ∀ i, J i → ℕ)
variable (T : ∀ i, Model (p i) (r i) ≃⋆ₐ[ℂ] Matrix (Fin (N a i)) (Fin (N a i)) ℂ)
variable (s : ∀ i, Y i → J i → Bool)

local notation "l" => (Ω : Filter ℕ)
local notation "A₀" => (CenterRankClassInternal.A (N a) p r T)
variable (C : Component a (Ω : Filter ℕ) (CenterRankClassInternal.A (N a) p r T) s)
local notation "d" => PrecisionColumnGerm.dim a l A₀ s C
local notation "Z₀" => cornerAtoms a Ω A₀ s C
local notation "φ" => actionOnGerms a Ω A₀ s C
local notation "α" => exactAction d l φ
local notation "B" => PrecisionRoundedGateReplay.gateRing l (tiles a)
local notation "Idx" => Fin (n + 1 + 3)
local notation "ι₀" => constantInclusion a Ω
local notation "s₀" => (fun i => s i (C.y i))
local notation "L" => leftRank a Ω p r T s C
local notation "R" => rightRank a Ω p r T s C
local notation "TC" => rankTransport (N a) p r s₀ T C.coords

abbrev finiteCenter (i : ℕ) : Subalgebra ℂ (M d i) :=
  coordinateAlgebra (A d L R TC i)

variable (H : ∀ i, HGen n → CornerUnitary
  (cut a (Ω : Filter ℕ) (CenterRankClassInternal.A (N a) p r T) s C i))

local notation "D" => commutant a l A₀ s C H

local instance : CharP B 2 := PrecisionGermCharacteristic.subring_charP l B

set_option maxHeartbeats 2000000 in
-- The root read and optional coordinate cuts use dependent matrix dimensions.
structure Data where
  positive : ∀ i, 0 < d i
  centerInternal : ∀ x, x ∈ centerIn D ↔ ∃ V : BSeq d,
    (∀ i, V.val i ∈ finiteCenter a Ω p r T s C i) ∧ q d l V = x
  centerCommutes : ∀ i {x y : M d i}, x ∈ finiteCenter a Ω p r T s C i →
    y ∈ finiteCenter a Ω p r T s C i → Commute x y
  centerStar : ∀ i {x : M d i}, x ∈ finiteCenter a Ω p r T s C i →
    xᴴ ∈ finiteCenter a Ω p r T s C i
  actionOnCenter : ∀ g, Set.MapsTo (α g) (centerIn D) (centerIn D)
  readRoot : ∀ {i j : Idx} (hij : i ≠ j) (b : B) (x : ℕ → MatrixMachineWitness.A),
    (x : Germ l MatrixMachineWitness.A) = b.val →
      φ (root i j hij b) = TracialUnitaryQuotient.q l d (fun k =>
        readComponent a Ω A₀ s C k (transvectionUnit i j hij (x k)))
  constantErgodic : ∀ x ∈ centerIn D,
    (∀ g, exactAction d l (constantAction a Ω A₀ s C) g x = x) →
      ∃ z : ℂ, x = z • (1 : RingQuotient d l)
  kill : ∀ j : Fin 4, φ (root (row n) (col n) (killIndex (n + 1)).property
    (gateRingEmbedding (tiles a) l (gateGerm l (tiles a) (equationGate (tiles a) j)))) = 1
  columnTransfer : ∀ x ∈ centerIn D,
    (∀ g ∈ (ColumnZero n).map ι₀, α g x = x) →
      ∀ g ∈ fixColumn (A := B) (0 : Idx), α g x = x
  preserveSigns : PreservesSigns d Ω Z₀ φ
  signs : SignData a Ω p r T s C preserveSigns
  signCentral : ∀ j, signElement d Ω Z₀ (signs.z j) ∈ centerIn D

variable [∀ i, Fintype (Y i)] [∀ i j, NeZero (p i j)] [∀ i j, NeZero (r i j)]

set_option maxHeartbeats 4500000 in
-- Discharge the component conclusions on the same selected normalized corner.
theorem data_of_selected
    (hk : Tendsto (k a) l atTop)
    (hp : ∀ i, Partition (Q a A₀ s i)) (hn : ∀ i y, Q a A₀ s i y ≠ 0)
    (ρ : ∀ i, Y i → ℝ) (hρ : PrecisionColumnGerm.LocalBound a A₀ s ρ)
    (hρ₀ : Tendsto (fun i => ρ i (C.y i)) l (𝓝 0))
    (η : ℕ → ℝ) (hη : Tendsto η l (𝓝 0)) (hLoc : LocalEstimate a l A₀ s C H η)
    (K : ℝ) (σ : ℕ → ℝ) (hσ : Tendsto σ l (𝓝 0))
    (hNear : Near a l A₀ s C H p r T K σ)
    (hRev : Rev a l A₀ s C H p r T σ)
    {c : ℝ} (hc : 0 < c)
    (hex : ∀ᶠ i in l, Expands (μ (A₀ i))
      (fun S => boundary (walk a A₀ i) (cutBits S)) c
      (univ.filter (fun j => s i (C.y i) j = true)))
    (hExit : Tendsto (fun i => boundary (walk a A₀ i) (s i (C.y i)) /
      cutMass (μ (A₀ i)) (s i (C.y i))) l (𝓝 0))
    (U : HSign n → TracialUnitaryQuotient.Seqs (N a))
    (hU : ∀ j i y, Commute (U j i : CMat (N a) i) (Q a A₀ s i y))
    (hF : ∀ j, ∃ f : ∀ i, J i → ℝ, U j = TracialCenterSignRounding.signUnits (N a) A₀ f)
    (hCov : let z := fun j => selected a l A₀ s hp C (U j) (hU j)
      ∀ (ij : RootIndex n) j, act a l A₀ s C (.inl (ij, j)) * z j *
        (act a l A₀ s C (.inl (ij, j)))⁻¹ = if ij.val.2 = j then z j * z ij.val.1 else z j)
    (hConst : ∀ t : POneLetter (n + 1),
      Commute (act a l A₀ s C (.inr (.inl t))) (selected a l A₀ s hp C (U 0) (hU 0)))
    (hMark : let j := topThree (n + 1) 1
      let z := selected a l A₀ s hp C (U j) (hU j)
      let v := act a l A₀ s C (.inr (.inr ()))
      v * z * v⁻¹ * z ≠ 1) :
    Nonempty (Data a Ω p r T s C H) := by
  let (i : ℕ) (j : Marked (s i (C.y i))) : NeZero (L i j) :=
    inferInstanceAs (NeZero (p i j.val))
  have hInt := internal_commutant a Ω p r T s C H K σ hσ hNear hRev
  have hPres := preserves_selected_signs a Ω p r T s C H hk hp η hη hLoc K σ hσ hNear hRev
  obtain ⟨z⟩ := selected_sign_data a Ω p r T s C hPres hk hp hn ρ hρ hρ₀ U hU hF hCov hConst hMark
  have hCenter := center_iff_internal d L R TC Ω D hInt
  refine ⟨{
    positive := fun i => Fintype.card_pos_iff.mpr (C.coords i).nonempty
    centerInternal := hCenter
    centerCommutes := fun i => coordinate_commute (A d L R TC i)
    centerStar := fun i => coordinate_star (A d L R TC i)
    actionOnCenter := action_preserves_center a Ω p r T s C H hk hp η hη hLoc
    readRoot := fun hij b x hx => root_any_coefficients a Ω A₀ s C hij b x hx
    constantErgodic := fun _ hx hg =>
      full_center_constant_ergodic a Ω p r T s C H hInt hp hn hc hex hExit hx hg
    kill := equation_roots_trivial a Ω A₀ s C
    columnTransfer := fun _ hx hg =>
      full_center_column_transfer a Ω p r T s C H hInt hk hp hn ρ hρ hρ₀ hx hg
    preserveSigns := hPres
    signs := z
    signCentral := fun j => ?_ }⟩
  have he := same_sign_subgroup (N a) p r s₀ T C.coords l
  have hz := (z.z j).property
  change (z.z j).val ∈ signSubgroup d l Z₀ at hz
  change signSubgroup d l (A d L R TC) = signSubgroup d l Z₀ at he
  rw [← he] at hz
  exact (hCenter _).2 (signElement_coordinates d L R TC Ω ⟨(z.z j).val, hz⟩)

end Papers.LowTotalDegree.BCSHalting.PrecisionStandaloneComponent
