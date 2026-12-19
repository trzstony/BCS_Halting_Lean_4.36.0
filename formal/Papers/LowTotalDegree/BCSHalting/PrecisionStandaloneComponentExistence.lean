module
public import Papers.LowTotalDegree.BCSHalting.PrecisionAmbientSharedH
public import Papers.LowTotalDegree.BCSHalting.PrecisionRankClassSelection
public import Papers.LowTotalDegree.BCSHalting.PrecisionStandaloneComponent
public import Papers.LowTotalDegree.BCSHalting.ALTFiniteReconstruction
import Mathlib.Tactic

/-! Export the actual ergodic selected component, without appealing
to the later contradiction or reselecting any corner or polar family. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionStandaloneComponentExistence
open Turing Filter Matrix Finset MatrixMachineWitness MatrixGroupGeneration
open PrecisionCountersequence PrecisionCountersequenceAction PrecisionCountersequenceGaps
open PrecisionCountersequencePartition PrecisionRankClassSelection PrecisionAmbientCenter
open EJTracialGap EJPrecisionBounds
open PrecisionFiniteCompiler PrecisionHSelected PrecisionHLocal PrecisionHExactNormalization
open PrecisionKilledComponent PrecisionActualComponentSigns PrecisionActualSignCovariance
open PrecisionSelectedKills
open PrecisionStandaloneComponent PrecisionSelectedRelativeModel
open PrecisionHRootConjugation
open PrecisionCoordinateReconstruction PrecisionUniformFromRankModel
open CenterRankClassInternal CenterLiveExpandingPartition CenterMarkovBoundary
open CornerWordLocalEnvelope
open CornerWordTransport WeightedCutBoundary WeightedCutIteration
open scoped Topology Matrix.Norms.Frobenius ComplexOrder

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
variable {n : ℕ} {h : PrecisionFiniteCompiler.Bounds n} {M₀ : TM0.Machine Γ Λ}
variable (a : ℕ → Counterexample n h M₀) (Ω : Ultrafilter ℕ)
set_option maxHeartbeats 1200000 in
-- The existential packages all original rank labels, masks, and polar data.
def ExistsComponent : Prop :=
  ∃ (J : ℕ → Type) (hJ : ∀ i, Fintype (J i)) (eJ : ∀ i, DecidableEq (J i))
    (p r : ∀ i, J i → ℕ)
    (T : ∀ i, CenterMaskedRankModel.Model (p i) (r i) ≃⋆ₐ[ℂ]
      Matrix (Fin (N a i)) (Fin (N a i)) ℂ)
    (Y : ℕ → Type) (s : ∀ i, Y i → J i → Bool),
    let _ : ∀ i, Fintype (J i) := hJ
    let _ : ∀ i, DecidableEq (J i) := eJ
    let A := CenterRankClassInternal.A (N a) p r T
    ∃ (C : Component a (Ω : Filter ℕ) A s)
      (H : ∀ i, HGen n → CornerUnitary (cut a (Ω : Filter ℕ) A s C i)),
      Nonempty (Data a Ω p r T s C H)

variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (p r : ∀ i, J i → ℕ) [∀ i j, NeZero (p i j)] [∀ i j, NeZero (r i j)]
variable (T : ∀ i : ℕ, Matrix (Σ j : J i, Fin (p i j) × Fin (r i j))
  (Σ j : J i, Fin (p i j) × Fin (r i j)) ℂ ≃⋆ₐ[ℂ]
    Matrix (Fin (N a i)) (Fin (N a i)) ℂ)

set_option synthInstance.maxHeartbeats 400000 in
-- Resolve the dependent original and selected dimensions in the same construction.
set_option maxHeartbeats 3500000 in
-- Select once against the simultaneous column, sign and H budgets.
theorem exists_of_ambient_model
    (hΩ : (Ω : Filter ℕ) ≤ atTop) (hk : Tendsto (k a) Ω atTop)
    (hInt : HasInternalRankModel (dimensions a) p r T Ω
      (hCommutant (matrixRepresentation Ω a hk))) :
    ExistsComponent a Ω := by
  classical
  let l : Filter ℕ := Ω
  let A := CenterRankClassInternal.A (dimensions a) p r T
  obtain ⟨D⟩ := exists_ambient_data a Ω hk p r T hΩ hInt
  let Y (i : ℕ) := Labels (A i) (D.blocks i) (D.label i)
  let _ (i : ℕ) : Nonempty (Y i) := D.nonempty i
  let m (i : ℕ) (y : Y i) := mask (A i) (D.blocks i) (D.label i) y
  let ex (i : ℕ) := exceptional (A i) (D.blocks i) (D.label i)
  let (i : ℕ) : Nonempty (Fin (N a i)) := Fin.pos_iff_nonempty.mp (a i).dim_pos
  have hp : ∀ i, UniformWordProjections.Partition (Q a A m i) := D.parti
  have hn : ∀ i y, Q a A m i y ≠ 0 := D.live
  have hCZ (j : HSign n) (i : ℕ) (y : Y i) :
      Commute (D.Z j i : Matrix (Fin (N a i)) (Fin (N a i)) ℂ) (Q a A m i y) :=
    D.hZComm j i (m i y)
  have hCW (i : ℕ) (y : Y i) :
      Commute (D.W i : Matrix (Fin (N a i)) (Fin (N a i)) ℂ) (Q a A m i y) := D.hWComm i (m i y)
  obtain ⟨v, σ, raw, K, hσ, hraw, hSum, hRaw, hNear, hRev, hEdit⟩ :=
    PrecisionAmbientSharedH.exists_budget a Ω hk p r T hΩ hInt m hp hn
  let other (i : ℕ) (y : Y i) := σ i y + hCost a A m raw i y
  have hother (i : ℕ) (y : Y i) : 0 ≤ other i y :=
    add_nonneg (hσ i y) (add_nonneg (hraw i y) (PrecisionHPolar.polarCost_nonneg _ _))
  have hMean : Tendsto (fun i => ∑ y, mass (Q a A m i y) * other i y) l (𝓝 0) := by
    simpa only [CenterSharedPolars.mass, CornerWordLocalEnvelope.mass, Fintype.card_fin] using hSum
  obtain ⟨ρ, C, hρ, hρ₀, hOther, _, hExpand, hExit, hCov, hConst, _, hMark⟩ :=
    exists_component_with_actual_signs a l A m hk hp hn D.boundary_zero
      ex D.expands D.exceptional_zero
      other hother hMean D.Z D.W D.hZ D.hW hCZ hCW D.hSq
  have hSig : Tendsto (fun i => σ i (C.y i)) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hOther
      (fun i => hσ i (C.y i)) (fun i => le_add_of_nonneg_right
        (add_nonneg (hraw i (C.y i)) (PrecisionHPolar.polarCost_nonneg _ _)))
  have hRawLim : Tendsto (fun i => raw i (C.y i)) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hOther
      (fun i => hraw i (C.y i)) (fun i => by
        dsimp [other, hCost]
        linarith [hσ i (C.y i),
          PrecisionHPolar.polarCost_nonneg (a i).unitary (Q a A m i (C.y i))])
  let H (i : ℕ) (j : HGen n) := v i j (C.y i)
  let δ (i : ℕ) := Real.sqrt (σ i (C.y i))
  have hδ : Tendsto δ l (𝓝 0) := by
    simpa only [δ, Real.sqrt_zero] using hSig.sqrt
  obtain ⟨η, hη, hLoc⟩ :=
    local_estimate_of_given_polars a l A m C H hp hn raw hRaw hRawLim δ hδ
    (fun i j => hEdit i (C.y i) j)
  have hNc : Near a l A m C H p r T K (fun i => σ i (C.y i)) :=
    .of_forall (fun i X => hNear i (C.y i) X)
  have hRc : Rev a l A m C H p r T (fun i => σ i (C.y i)) :=
    .of_forall (fun i X hEX => hRev i (C.y i) X hEX)
  refine ⟨J, inferInstance, inferInstance, p, r, T, Y, m, C, H, ?_⟩
  exact data_of_selected a Ω p r T m C H hk hp hn ρ hρ hρ₀
    η hη hLoc K _ hSig hNc hRc
    (div_pos (gapCoeff_pos (zero_lt_one.trans_le (pFactor_pos n))) (by norm_num)) hExpand hExit
    D.Z hCZ D.hZForm hCov hConst hMark

set_option synthInstance.maxHeartbeats 400000 in
-- Install the actual rank labels returned by the ambient coordinate reconstruction.
set_option maxHeartbeats 1600000 in
-- No internality assumption remains in the stated countersequence theorem.
omit [∀ i j, NeZero (p i j)] [∀ i j, NeZero (r i j)] in
theorem exists_component (hΩ : (Ω : Filter ℕ) ≤ atTop) (hk : Tendsto (k a) Ω atTop) :
    ExistsComponent a Ω := by
  obtain ⟨J₀, hJ, hE, p₀, r₀, hp, hr, T₀, hI⟩ :=
    ambient_of_coordinate_reconstruction ALTFiniteReconstruction.coordinate_reconstruction
      a Ω hΩ hk
  let _ : ∀ i, Fintype (J₀ i) := hJ
  let _ : ∀ i, DecidableEq (J₀ i) := hE
  let _ : ∀ i j, NeZero (p₀ i j) := hp
  let _ : ∀ i j, NeZero (r₀ i j) := hr
  exact exists_of_ambient_model a Ω p₀ r₀ T₀ hΩ hk hI

end Papers.LowTotalDegree.BCSHalting.PrecisionStandaloneComponentExistence
