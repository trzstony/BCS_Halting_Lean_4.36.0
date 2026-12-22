module

public import Papers.LowTotalDegree.BCSHalting.PrecisionSelectedCovarianceContradiction
public import Papers.LowTotalDegree.BCSHalting.PrecisionSelectedMarkAction
public import Papers.LowTotalDegree.BCSHalting.PrecisionSelectedRankSigns
import Mathlib.Tactic

/-! The same marked component and its H polars give the internal rank
commutant, sign preservation and constant ergodicity used by replay. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionSelectedRankContradiction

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
open PrecisionSelectedRelativeModel PrecisionHNormalization PrecisionSelectedRankSigns
open CornerWordTransport CornerBasisTransfer CornerSelectedCovariance UniformWordProjections
open CenterMarkovNormalized WeightedAlmostErgodic WeightedCutBoundary WeightedCutIteration
open WeightedCutGlobal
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
local notation "v[" t "]" => act a l A₀ s C t

variable [∀ i, Fintype (Y i)]
variable (H : ∀ i, HGen n → CornerUnitary
  (cut a (Ω : Filter ℕ) (CenterRankClassInternal.A (N a) n₀ r₀ T₀) s C i))
variable [∀ i j, NeZero (n₀ i j)] [∀ i j, NeZero (r₀ i j)]

set_option maxHeartbeats 2500000 in
-- There is no second selection, additional center hypothesis, or new signs.
theorem impossible_of_selected_rank_data
    (hΩ : l ≤ atTop) (hk : Tendsto (k a) l atTop)
    (hp : ∀ i, Partition (Q a A₀ s i)) (hn : ∀ i y, Q a A₀ s i y ≠ 0)
    (ρ : ∀ i, Y i → ℝ) (hρ : LocalBound a A₀ s ρ)
    (hρ₀ : Tendsto (fun i => ρ i (C.y i)) l (𝓝 0))
    (η : ℕ → ℝ) (hη : Tendsto η l (𝓝 0)) (hLoc : LocalEstimate a l A₀ s C H η)
    (K : ℝ) (σ : ℕ → ℝ) (hσ : Tendsto σ l (𝓝 0))
    (hNear : Near a l A₀ s C H n₀ r₀ T₀ K σ)
    (hRev : Rev a l A₀ s C H n₀ r₀ T₀ σ)
    (hr : 10 ^ (12 : ℕ) ≤ Fintype.card (HSign n))
    {c : ℝ} (hc : 0 < c)
    (hex : ∀ᶠ i in l, Expands (μ (A₀ i))
      (fun T => boundary (walk a A₀ i) (cutBits T)) c
      (univ.filter (fun j => s i (C.y i) j = true)))
    (hExit : Tendsto (fun i => boundary (walk a A₀ i) (s i (C.y i)) /
      cutMass (μ (A₀ i)) (s i (C.y i))) l (𝓝 0))
    (U : HSign n → Seqs (N a))
    (hU : ∀ j i y, Commute (U j i : CMat (N a) i) (Q a A₀ s i y))
    (hF : ∀ j, ∃ f : ∀ i, J i → ℝ, U j = TracialCenterSignRounding.signUnits (N a) A₀ f)
    (hCov : let z := fun j => selected a l A₀ s hp C (U j) (hU j)
      ∀ (ij : RootIndex n) j, v[.inl (ij, j)] * z j * (v[.inl (ij, j)])⁻¹ =
        if ij.val.2 = j then z j * z ij.val.1 else z j)
    (hConst : ∀ t : POneLetter (n + 1),
      Commute (v[.inr (.inl t)]) (selected a l A₀ s hp C (U 0) (hU 0)))
    (hMark : let z := selected a l A₀ s hp C (U (topThree (n + 1) 1)) (hU (topThree (n + 1) 1))
      let v := v[.inr (.inr ())]
      v * z * v⁻¹ * z ≠ 1) :
    False := by
  have hPres := preserves_selected_signs a Ω n₀ r₀ T₀ s C H
    hk hp η hη hLoc K σ hσ hNear hRev
  have hFixedPres : PreservesSigns d Ω Z₀ (constantAction a Ω A₀ s C) := by
    rw [fixed_alphabet_action]
    exact fun g x hx => hPres (constantInclusion a Ω g) x hx
  have hErg := constant_ergodic a Ω A₀ s C hΩ hFixedPres hp hn hc hex hExit
  rw [fixed_alphabet_action] at hErg
  let z (j : HSign n) : Signs d Ω Z₀ :=
    ⟨selected a l A₀ s hp C (U j) (hU j),
      selected_sign_mem a Ω n₀ r₀ T₀ s C hp _ (hU j) (hF j)⟩
  refine PrecisionSelectedCovarianceContradiction.impossible_of_selected_token_covariance
    a Ω A₀ s C Z₀ hPres hΩ hk hp hn ρ hρ hρ₀ hr hErg z hCov hConst ?_
  rw [← PrecisionSelectedMarkAction.act_mark a Ω A₀ s C]
  exact hMark

end Papers.LowTotalDegree.BCSHalting.PrecisionSelectedRankContradiction
