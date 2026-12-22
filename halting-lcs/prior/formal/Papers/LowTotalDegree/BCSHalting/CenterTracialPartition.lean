module
public import Papers.LowTotalDegree.BCSHalting.CenterCompressionInvariance
public import Papers.LowTotalDegree.BCSHalting.CenterExactBoundedLift
public import Papers.LowTotalDegree.BCSHalting.CenterWalkControls
public import Papers.LowTotalDegree.BCSHalting.CenterSlowAmbientControls
public import Papers.LowTotalDegree.BCSHalting.TracialCenterSpectralCovariance
import Mathlib.Tactic

/-! Select finite expanding blocks from an exact tracially invariant
real center and the actual completed conjugation gap. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterTracialPartition
open Filter Finset Matrix TracialMatrixQuotient TracialQuotientAction TracialActionGeometry
open TracialCenterSpectralCovariance TracialHilbertAction ALTTracialTransition ALTTracialEnergy
open ALTActualGapSmoothing ALTMatrixSmoothing
open ALTLazyOperatorBridge HilbertFixedProjection
open CenterSignRounding CenterMarkovNormalized CenterUniformCompression CenterCompressionInvariance
open CenterWalkControls CenterExpandingPartitionSequence CenterSlowAmbientControls
open WeightedCutBoundary WeightedCutGlobal WeightedCutGreedy WeightedCutIteration
open scoped Topology Matrix.Norms.Frobenius

variable {S : Type} [Fintype S] [Nonempty S]
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (dim : ℕ → ℕ) [∀ i, Nonempty (Fin (dim i))]
variable (A : ∀ i, Atoms (J i) (Fin (dim i)))
variable (U : S → ALTTracialTransition.Units dim)

def chosenGen (g : S) (b : Bool) (i : ℕ) : unitary (M dim i) :=
  if b then star (U g i) else U g i

def ExactCenterInvariant (l : Filter ℕ) : Prop :=
  ∀ (g : S) (b : Bool) (f : ∀ i, J i → ℝ) (hf : ∀ i j, |f i j| ≤ 1),
    ∃ (a : ∀ i, J i → ℝ) (ha : ∀ i j, |a i j| ≤ 1),
      inner (embedUnits dim l (TracialUnitaryQuotient.q l dim (chosenGen dim U g b)))
        (q dim l (ofCoefficients dim A f hf)) = q dim l (ofCoefficients dim A a ha)

set_option maxHeartbeats 1000000 in
-- Definitional equality passes through matrix-valued subtype multiplication.
theorem invariant_uniform_defect (l : Filter ℕ)
    (h : ExactCenterInvariant dim A U l) :
    ∃ e : ℕ → ℝ, Tendsto e l (𝓝 0) ∧ (∀ i, 0 ≤ e i) ∧
      ∀ i (f : J i → ℝ), (∀ j, |f j| ≤ 1) → defect (A i) (fun g => U g i) f ≤ e i := by
  apply uniform_defect l A (fun i g => U g i)
  intro f hf
  apply defect_of_invariance l A (fun i g => U g i) f
  intro g b
  obtain ⟨a, ha, hEq⟩ := h g b f hf
  refine ⟨a, ?_⟩
  have hv := CenterExactBoundedLift.coefficient_conj_vanishes dim l A
    (chosenGen dim U g b) f a hf ha hEq
  simpa only [chosenGen] using hv

theorem partition_of_invariant_center (Ω : Ultrafilter ℕ)
    [NormOneClass (Op dim Ω)]
    (hΩ : (Ω : Filter ℕ) ≤ atTop) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hg : ∀ x ∈ (fixedSubspace (isoFamily dim Ω U))ᗮ,
      κ * ‖x‖ ^ 2 ≤ completedEnergy dim Ω U x)
    (h : ExactCenterInvariant dim A U Ω) :
    ∃ (R : ∀ i, Finset (J i)) (blocks : ∀ i, List (Finset (J i)))
      (label : ∀ i, J i → Option (Fin (blocks i).length)),
      Tendsto (fun i => mass (μ (A i)) (R i)) Ω (𝓝 0) ∧
      (∀ i x, label i x = none ↔ x ∈ R i) ∧
      (∀ i x j, label i x = some j ↔ x ∈ (blocks i).get j) ∧
      (∀ i j, Expands (μ (A i)) (fun F => boundary (w (A i) (fun g => U g i)) (cutBits F))
        (κ / 64) ((blocks i).get j)) ∧
      Tendsto (fun i => ∑ j, boundary (w (A i) (fun g => U g i))
        (fun x => decide (label i x = j))) Ω (𝓝 0) := by
  obtain ⟨e, he, he₀, heU⟩ := invariant_uniform_defect dim A U Ω h
  obtain ⟨d, β, _, hβ, hβ₀, heD, hcontrols⟩ :=
    exists_slow_controls dim Ω U κ hκ hκ1 hΩ hg e he₀ he
  have hSlack : Tendsto (fun i => β i + (d i : ℝ) * e i) Ω (𝓝 0) := by
    simpa only [add_zero] using hβ.add heD
  have hSlack₀ (i : ℕ) : 0 ≤ β i + (d i : ℝ) * e i :=
    add_nonneg (hβ₀ i) (mul_nonneg (Nat.cast_nonneg _) (he₀ i))
  exact partition_sequence (Ω : Filter ℕ) (tendsto_id.mono_left hΩ)
    A (fun i g => U g i) hκ d _ hSlack hSlack₀
    (fun i f hf => (controls_transfer (A i) (fun g => U g i) (d i) hκ
      (hβ₀ i) (he₀ i) (hcontrols i) (heU i) f hf).1)
    (fun i f hf => (controls_transfer (A i) (fun g => U g i) (d i) hκ
      (hβ₀ i) (he₀ i) (hcontrols i) (heU i) f hf).2)

end Papers.LowTotalDegree.BCSHalting.CenterTracialPartition
