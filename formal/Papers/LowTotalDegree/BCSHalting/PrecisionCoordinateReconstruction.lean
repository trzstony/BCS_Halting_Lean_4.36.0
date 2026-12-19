module

public import Papers.LowTotalDegree.BCSHalting.ALTRankAlgebraData
public import Papers.LowTotalDegree.BCSHalting.PrecisionUniformFromRankModel
import Mathlib.Tactic

/-! Pass the exact finite tuple and completed Kazhdan estimate of the
original countersequence to a coordinate reconstruction theorem. Its
output is interpreted in the unchanged original H relative commutant. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionCoordinateReconstruction

open Turing Filter Matrix
open ALTRankAlgebraData ALTTracialTransition ALTTracialEnergy ALTActualGapSmoothing
open CenterRankExpectationActual CenterRankClassInternal
open TracialMatrixQuotient TracialHilbertAction HilbertFixedProjection
open PrecisionFixedVerifier PrecisionFiniteCompiler PrecisionCountersequence
open PrecisionCountersequenceAction PrecisionCountersequenceGaps PrecisionAmbientCenter
open PrecisionAmbientHModel PrecisionUniformFromRankModel
open EJTracialGap EJPrecisionBounds MatrixSOSKazhdanInputs MatrixGroupGeneration
open scoped Topology

/-- The coordinate rank data realizes the commutant of the given tuple's
literal images in the tracial ring. -/
abbrev RankDataModels {S : Type} [Fintype S] [Nonempty S]
    (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ) (U : S → ALTTracialTransition.Units dim)
    (D : ∀ i, Data (d := Fin (dim i))) : Prop :=
  let _ : ∀ i, Fintype (D i).J := fun i => (D i).fintype
  let _ : ∀ i, DecidableEq (D i).J := fun i => (D i).decEq
  let _ : ∀ i j, NeZero ((D i).mult j) := fun i j => (D i).mult_pos j
  Model dim Ω (fun i => (D i).size) (fun i => (D i).mult) (fun i => (D i).transport) U

/-- General finite-tuple reconstruction interface, with the same
complement-gap normalization as the completed conjugation action. -/
def CoordinateReconstruction : Prop :=
  ∀ {S : Type} [Fintype S] [Nonempty S] (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
    (U : S → ALTTracialTransition.Units dim) (κ : ℝ),
    0 < κ → κ ≤ 1 → (Ω : Filter ℕ) ≤ atTop →
    (∀ᶠ i in (Ω : Filter ℕ), 0 < dim i) →
    (∀ x ∈ (fixedSubspace (isoFamily dim Ω U))ᗮ,
      κ * ‖x‖ ^ 2 ≤ completedEnergy dim Ω U x) →
    ∃ D : ∀ i, Data (d := Fin (dim i)), RankDataModels dim Ω U D

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
variable {n : ℕ} {h : Bounds n} {M₀ : TM0.Machine Γ Λ}

/-- Reconstruction for the actual measured tuple identifies exactly the
commutant of the whole original matrix-generated H group. -/
theorem internal_of_rank_data (a : ℕ → Counterexample n h M₀) (Ω : Ultrafilter ℕ)
    (hk : Tendsto (fun i => (a i).k) Ω atTop)
    (D : ∀ i, Data (d := Fin ((a i).dim))) (hD : RankDataModels (dimensions a) Ω (U a) D) :
    let _ : ∀ i, Fintype (D i).J := fun i => (D i).fintype
    let _ : ∀ i, DecidableEq (D i).J := fun i => (D i).decEq
    let _ : ∀ i j, NeZero ((D i).size j) := fun i j => (D i).size_pos j
    HasInternalRankModel (dimensions a) (fun i => (D i).size) (fun i => (D i).mult)
      (fun i => (D i).transport) Ω (hCommutant (matrixRepresentation Ω a hk)) := by
  dsimp only [RankDataModels] at hD
  dsimp only
  intro x
  rw [mem_iff_fixed_generators a Ω hk x]
  exact hD x

/-- No hypothesis on selected corners or modified counterexamples is
needed. The generic theorem is applied at the original dimensions. -/
theorem ambient_of_coordinate_reconstruction (hRec : CoordinateReconstruction) :
    AmbientReconstruction n h M₀ := by
  intro a Ω hΩ hk
  let κ := gapCoeff (S := HLetter (n + 1)) (hFactor n)
  have hB : (1 : ℝ) ≤ hFactor n := by
    have hNat : 1 ≤ hFactor n := by unfold hFactor diagonalMajorant; omega
    exact_mod_cast hNat
  have hκ : 0 < κ := gapCoeff_pos (zero_lt_one.trans_le hB)
  have hκ' : κ ≤ 1 := gapCoeff_le_one hB
  obtain ⟨D, hD⟩ := hRec (dimensions a) Ω (U a) κ hκ hκ' hΩ
    (.of_forall fun i => (a i).dim_pos) (gap_indexed a Ω hk)
  refine ⟨fun i => (D i).J, fun i => (D i).fintype, fun i => (D i).decEq,
    fun i => (D i).size, fun i => (D i).mult, fun i j => (D i).size_pos j,
    fun i j => (D i).mult_pos j, fun i => (D i).transport, ?_⟩
  exact internal_of_rank_data a Ω hk D hD

theorem uniform_cutoff_of_coordinate_reconstruction (hRec : CoordinateReconstruction)
    (hr : 10 ^ (12 : ℕ) ≤ Fintype.card (PrecisionActualSignCovariance.HSign n)) :
    UniformCutoff n h M₀ :=
  uniform_cutoff n h M₀ hr (ambient_of_coordinate_reconstruction hRec)

end Papers.LowTotalDegree.BCSHalting.PrecisionCoordinateReconstruction
