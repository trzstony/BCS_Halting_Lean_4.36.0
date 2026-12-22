module
public import Papers.LowTotalDegree.BCSHalting.PrecisionCountersequencePartition
public import Papers.LowTotalDegree.BCSHalting.CenterLiveExpandingPartition
import Mathlib.Tactic

/-! Produce the concrete nonzero corner partition of the actual
countersequence, from its internal center representatives. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionCountersequenceLivePartition
open Turing Filter Finset Matrix
open MatrixMachineWitness MatrixGroupGeneration MatrixSOSKazhdanInputs
open PrecisionCountersequence PrecisionCountersequenceGaps PrecisionWorstWords
open CenterTracialPartition CenterSignRounding CenterMarkovNormalized CenterMarkovBoundary
open PrecisionCountersequencePartition CenterLiveExpandingPartition CenterPartitionSupport
open WeightedCutBoundary WeightedCutGlobal WeightedCutIteration
open scoped Topology Matrix.Norms.Frobenius

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
variable {n : ℕ} {h : PrecisionFiniteCompiler.Bounds n} {M₀ : TM0.Machine Γ Λ}
variable (a : ℕ → Counterexample n h M₀)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (A : ∀ i, Atoms (J i) (Fin ((a i).dim)))

local instance (i : ℕ) : Nonempty (Fin ((a i).dim)) := ⟨⟨0, (a i).dim_pos⟩⟩

theorem exists_live_partition (Ω : Ultrafilter ℕ)
    (hk : Tendsto (fun i => (a i).k) Ω atTop) (hΩ : (Ω : Filter ℕ) ≤ atTop)
    (hInv : ExactCenterInvariant (dimensions a) A (family a (pLabel (n + 1))) Ω) :
    ∃ (blocks : ∀ i, List (Finset (J i)))
      (label : ∀ i, J i → Option (Fin (blocks i).length)),
      let Y (i : ℕ) := Labels (A i) (blocks i) (label i)
      let s (i : ℕ) := mask (A i) (blocks i) (label i)
      let W (i : ℕ) := w (A i) (generatorMeasured (a i).unitary)
      (∀ i, Nonempty (Y i)) ∧
      (∀ i, UniformWordProjections.Partition (fun y => cutProj (A i) (s i y))) ∧
      (∀ i (y : Y i), cutProj (A i) (s i y) ≠ 0) ∧
      Tendsto (fun i => ∑ y : Y i, boundary (W i) (s i y)) Ω (𝓝 0) ∧
      Tendsto (fun i => WeightedCutGreedy.mass
        (fun y : Y i => CornerWordLocalEnvelope.mass (cutProj (A i) (s i y)))
        (exceptional (A i) (blocks i) (label i))) Ω (𝓝 0) ∧
      ∀ i (y : Y i), y ∉ exceptional (A i) (blocks i) (label i) →
        Expands (μ (A i)) (fun T => boundary (W i) (cutBits T)) (κ n / 64)
          (univ.filter (fun j => s i y j = true)) := by
  obtain ⟨R, L, lab, hR, hnone, hsome, hex, hsum⟩ :=
    PrecisionCountersequencePartition.exists_partition a Ω hk hΩ A hInv
  refine ⟨L, lab, fun i => live_nonempty (A i) (L i) (lab i),
    fun i => livePartition (A i) (L i) (lab i), fun i y => y.property, ?_, ?_, ?_⟩
  · exact hsum.congr' (Eventually.of_forall fun i =>
      (boundary_live_eq (A i) (L i) (lab i) (generatorMeasured (a i).unitary)).symm)
  · exact hR.congr' (Eventually.of_forall fun i =>
      (exception_mass (A i) (L i) (lab i) (R i) (hnone i)).symm)
  · intro i y hy
    apply expands_live (A i) (L i) (lab i) (generatorMeasured (a i).unitary)
      (κ n / 64) _ (hex i) y hy
    exact fun j x => hsome i x j

end Papers.LowTotalDegree.BCSHalting.PrecisionCountersequenceLivePartition
