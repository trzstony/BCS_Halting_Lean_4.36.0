module

public import Papers.LowTotalDegree.BCSHalting.PrecisionRankClassCenter
public import Papers.LowTotalDegree.BCSHalting.PrecisionRankClassSigns
public import Papers.LowTotalDegree.BCSHalting.PrecisionActualComponentSigns
import Mathlib.Tactic

/-! The actual ambient rank-class model determines the live partition
and the finite coordinate sign data together. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionRankClassSelection
open Turing Filter Matrix Finset MatrixMachineWitness MatrixSOSKazhdanInputs
open PrecisionCountersequence PrecisionCountersequenceGaps PrecisionCountersequenceAction
open PrecisionCountersequencePartition PrecisionCountersequenceLivePartition PrecisionAmbientCenter
open PrecisionRankClassCenter PrecisionRankClassSigns CenterRankClassInternal
open PrecisionCanonicalCenterWalk PrecisionWorstWords
open CenterSignRounding CenterMarkovBoundary CenterMarkovNormalized CenterLiveExpandingPartition
open WeightedCutBoundary WeightedCutGlobal WeightedCutIteration CornerWordLocalEnvelope
open PrecisionActualSignCovariance PrecisionSelectedKills PrecisionAmbientSignLift
open HaltingGroupWitness (value)
open scoped Topology Matrix.Norms.Frobenius

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
variable {n : ℕ} {h : PrecisionFiniteCompiler.Bounds n} {M₀ : TM0.Machine Γ Λ}
variable (a : ℕ → Counterexample n h M₀)
variable (Ω : Ultrafilter ℕ) (hk : Tendsto (fun i => (a i).k) Ω atTop)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (p r : ∀ i, J i → ℕ) [∀ i j, NeZero (p i j)]
variable (T : ∀ i : ℕ,
  Matrix (Σ j : J i, Fin (p i j) × Fin (r i j)) (Σ j : J i, Fin (p i j) × Fin (r i j)) ℂ
    ≃⋆ₐ[ℂ] Matrix (Fin ((a i).dim)) (Fin ((a i).dim)) ℂ)

abbrev atom (i : ℕ) := CenterRankClassInternal.A (dimensions a) p r T i

structure LiveData where
  blocks : ∀ i, List (Finset (J i))
  label : ∀ i, J i → Option (Fin (blocks i).length)
  nonempty : ∀ i, Nonempty (Labels (atom a p r T i) (blocks i) (label i))
  parti : ∀ i, UniformWordProjections.Partition (fun y =>
    cutProj (atom a p r T i) (mask (atom a p r T i) (blocks i) (label i) y))
  live : ∀ i (y : Labels (atom a p r T i) (blocks i) (label i)),
    cutProj (atom a p r T i) (mask (atom a p r T i) (blocks i) (label i) y) ≠ 0
  boundary_zero : Tendsto (fun i => ∑ y : Labels (atom a p r T i) (blocks i) (label i),
    boundary (w (atom a p r T i) (generatorMeasured (a i).unitary))
      (mask (atom a p r T i) (blocks i) (label i) y)) Ω (𝓝 0)
  exceptional_zero : Tendsto (fun i => WeightedCutGreedy.mass
    (fun y : Labels (atom a p r T i) (blocks i) (label i) => mass
      (cutProj (atom a p r T i) (mask (atom a p r T i) (blocks i) (label i) y)))
    (exceptional (atom a p r T i) (blocks i) (label i))) Ω (𝓝 0)
  expands : ∀ i (y : Labels (atom a p r T i) (blocks i) (label i)),
    y ∉ exceptional (atom a p r T i) (blocks i) (label i) →
      Expands (μ (atom a p r T i))
        (fun F => boundary (w (atom a p r T i) (generatorMeasured (a i).unitary)) (cutBits F))
        (κ n / 64) (univ.filter fun j => mask (atom a p r T i) (blocks i) (label i) y j = true)

set_option synthInstance.maxHeartbeats 240000 in
-- Resolve tracial quotient instances before specializing the internal center.
set_option maxHeartbeats 900000 in
-- Elaborate the actual dependent matrix dimensions and generator family.
theorem exists_live_data (hΩ : (Ω : Filter ℕ) ≤ atTop)
    (hInt : HasInternalRankModel (dimensions a) p r T Ω
      (hCommutant (matrixRepresentation Ω a hk))) :
    Nonempty (LiveData a Ω p r T) := by
  obtain ⟨B, lab, hne, hp, hn, hb, he, hex⟩ :=
    exists_live_partition a (CenterRankClassInternal.A (dimensions a) p r T) Ω hk hΩ
      (invariant_from_internal_model a Ω hk p r T hInt)
  exact ⟨⟨B, lab, hne, hp, hn, hb, he, hex⟩⟩

structure AmbientData extends LiveData a Ω p r T where
  Z : HSign n → TracialUnitaryQuotient.Seqs (dimensions a)
  W : TracialUnitaryQuotient.Seqs (dimensions a)
  hZ : represented a Ω hk Z
  hW : TracialUnitaryQuotient.q Ω (dimensions a) W =
    TracialUnitaryQuotient.q Ω (dimensions a) (fun i => value (a i).unitary (markedWord (n + 1)))
  hSq : ∀ j, Z j * Z j = 1
  hZComm : ∀ j i (c : J i → Bool), Commute (Z j i).val (cutProj (atom a p r T i) c)
  hWComm : ∀ i (c : J i → Bool), Commute (W i).val (cutProj (atom a p r T i) c)
  hZForm : ∀ j, ∃ f : ∀ i, J i → ℝ, Z j = TracialCenterSignRounding.signUnits (dimensions a)
    (atom a p r T) f
  hWForm : ∃ f : ∀ i, J i → ℝ, W = TracialCenterSignRounding.signUnits (dimensions a)
    (atom a p r T) f

set_option synthInstance.maxHeartbeats 240000 in
-- The live ranks and the exact signs use the same original quotient.
theorem exists_ambient_data (hΩ : (Ω : Filter ℕ) ≤ atTop)
    (hInt : HasInternalRankModel (dimensions a) p r T Ω
      (hCommutant (matrixRepresentation Ω a hk))) :
    Nonempty (AmbientData a Ω hk p r T) := by
  obtain ⟨D⟩ := exists_live_data a Ω hk p r T hΩ hInt
  obtain ⟨Z, W, hZ, hW, hSq, hZC, hWC, hZF, hWF⟩ := exists_actual_sign_family a Ω hk p r T hInt
  exact ⟨⟨D, Z, W, hZ, hW, hSq, hZC, hWC, hZF, hWF⟩⟩

end Papers.LowTotalDegree.BCSHalting.PrecisionRankClassSelection
