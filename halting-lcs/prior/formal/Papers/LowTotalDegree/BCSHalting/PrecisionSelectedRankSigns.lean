module

public import Papers.LowTotalDegree.BCSHalting.PrecisionActualComponentSigns
public import Papers.LowTotalDegree.BCSHalting.PrecisionColumnCoefficientTransfer
public import Papers.LowTotalDegree.BCSHalting.PrecisionSelectedCenterErgodicity
public import Papers.LowTotalDegree.BCSHalting.PrecisionSelectedRelativeModel
public import Papers.LowTotalDegree.BCSHalting.CenterMaskedInternalRankModel
public import Papers.LowTotalDegree.BCSHalting.CenterCornerSigns
import Mathlib.Tactic

/-! The same marked component and its H polars give the internal rank
commutant and exact sign preservation used by the selected replay. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionSelectedRankSigns

open Turing Filter Matrix Finset
open CenterSignRounding CenterMarkovBoundary CenterCornerAtoms CenterRankClassAlgebra
open CenterMaskedRankModel CenterSelectedLocalCommutant
open TracialCenterInvariantL2 TracialCenterSignModule TracialHilbertAction
open TracialUnitaryQuotient HilbertSubgroupProjection
open MatrixMachineWitness MatrixSOSKazhdanInputs EJPOneProjection
open PrecisionFiniteCompiler PrecisionCountersequence PrecisionKilledComponent
open PrecisionSelectedKills
open PrecisionColumnGerm PrecisionColumnCoefficientTransfer
open PrecisionSelectedCenterErgodicity PrecisionHSelected PrecisionHRootConjugation
open PrecisionActualComponentSigns PrecisionActualSignCovariance
open PrecisionSelectedRelativeModel PrecisionHNormalization
open CornerWordTransport CornerBasisTransfer CornerSelectedCovariance UniformWordProjections
open WeightedAlmostErgodic WeightedCutIteration WeightedCutGlobal
open scoped Topology Matrix.Norms.Frobenius

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
variable {n : ℕ} {h : Bounds n} {M₀ : TM0.Machine Γ Λ}
variable (a : ℕ → Counterexample n h M₀) (Ω : Ultrafilter ℕ)
variable {J Y : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (n₀ r₀ : ∀ i, J i → ℕ)
variable (T₀ : ∀ i, Model (n₀ i) (r₀ i) ≃⋆ₐ[ℂ]
  Matrix (Fin (N a i)) (Fin (N a i)) ℂ)
variable (s : ∀ i, Y i → J i → Bool)

local notation "l" => (Ω : Filter ℕ)
local notation "A₀" => (CenterRankClassInternal.A (N a) n₀ r₀ T₀)
variable (C : Component a (Ω : Filter ℕ) (CenterRankClassInternal.A (N a) n₀ r₀ T₀) s)
local notation "d" => PrecisionColumnGerm.dim a l A₀ s C
local notation "Z₀" => cornerAtoms a Ω A₀ s C
local notation "φg" => actionOnGerms a Ω A₀ s C
local notation "φc" => MonoidHom.comp (actionOnGerms a Ω A₀ s C) (constantInclusion a Ω)

theorem fixed_alphabet_action :
    constantAction a Ω A₀ s C = φc := by
  ext g
  rfl

theorem cut_in_rank (i : ℕ) :
    cut a l A₀ s C i ∈ rankAlgebra (n₀ i) (r₀ i) (T₀ i) := by
  rw [show cut a l A₀ s C i = cutAmbient (n₀ i) (r₀ i) (s i (C.y i)) (T₀ i) from rfl,
    ← map_projection, projection_eq_embed]
  exact ⟨blockMask (n₀ i) (s i (C.y i)), rfl⟩

variable [∀ i, Fintype (Y i)]

theorem selected_sign_mem (hp : ∀ i, Partition (Q a A₀ s i))
    (U : Seqs (N a)) (hU : ∀ i y, Commute (U i : CMat (N a) i) (Q a A₀ s i y))
    (hF : ∃ f : ∀ i, J i → ℝ, U = TracialCenterSignRounding.signUnits (N a) A₀ f) :
    selected a l A₀ s hp C U hU ∈ Signs d Ω Z₀ := by
  obtain ⟨f, rfl⟩ := hF
  exact CenterCornerSigns.compressed_sign_mem (N a) A₀ (fun i => s i (C.y i)) C.coords
    l f (fun i => hU i (C.y i))

variable (H : ∀ i, HGen n → CornerUnitary
  (cut a (Ω : Filter ℕ) (CenterRankClassInternal.A (N a) n₀ r₀ T₀) s C i))
variable [∀ i j, NeZero (n₀ i j)] [∀ i j, NeZero (r₀ i j)]

set_option maxHeartbeats 2200000 in
-- All selected controls below use the same compressed H tuple.
theorem preserves_selected_signs
    (hk : Tendsto (k a) l atTop) (hp : ∀ i, Partition (Q a A₀ s i))
    (η : ℕ → ℝ) (hη : Tendsto η l (𝓝 0)) (hLoc : LocalEstimate a l A₀ s C H η)
    (K : ℝ) (σ : ℕ → ℝ) (hσ : Tendsto σ l (𝓝 0))
    (hNear : Near a l A₀ s C H n₀ r₀ T₀ K σ)
    (hRev : Rev a l A₀ s C H n₀ r₀ T₀ σ) :
    PreservesSigns d Ω Z₀ φg := by
  let D := commutant a l A₀ s C H
  have hD := fun x => mem_commutant_iff_supported a l A₀ s C H n₀ r₀ T₀
    (cut_in_rank a Ω n₀ r₀ T₀ s C) K σ hσ hNear hRev x
  have hNormal := PrecisionHExactNormalization.action_normalizes a l A₀ s C H hk hp η hη hLoc
  have hG := CenterMaskedInternalRankModel.preserves_old_signs (N a) n₀ r₀
    (fun i => s i (C.y i)) T₀ C.coords l D C.action hD hNormal
  intro g x hx
  exact hG ((Subgroup.inclusion PrecisionRoundedGateReplay.elementary_eq.le) g) x hx

end Papers.LowTotalDegree.BCSHalting.PrecisionSelectedRankSigns
