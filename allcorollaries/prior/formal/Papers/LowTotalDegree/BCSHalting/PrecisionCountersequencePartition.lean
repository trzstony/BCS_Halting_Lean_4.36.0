module
public import Papers.LowTotalDegree.BCSHalting.CenterTracialPartition
public import Papers.LowTotalDegree.BCSHalting.PrecisionGeneratorWalkReindex
public import Papers.LowTotalDegree.BCSHalting.ALTTheorem24
public import Papers.LowTotalDegree.BCSHalting.CenterExactBoundedLift
import Mathlib.Tactic

/-! Specialize the weighted partition to the literal countersequence
alphabet and the concrete P gap. Neither a gap nor an expanding
partition is taken as an additional hypothesis. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionCountersequencePartition
open Turing Filter Finset MatrixMachineWitness MatrixGroupGeneration MatrixSOSKazhdanInputs
open PrecisionCountersequence PrecisionCountersequenceGaps PrecisionWorstWords
open CenterTracialPartition CenterSignRounding CenterMarkovNormalized PrecisionGeneratorWalkReindex
open WeightedCutGreedy WeightedCutIteration WeightedCutGlobal WeightedCutBoundary
open TracialHilbertAction EJTracialGap EJPrecisionBounds
open scoped Topology Matrix.Norms.Frobenius

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
variable {n : ℕ} {h : PrecisionFiniteCompiler.Bounds n} {M₀ : TM0.Machine Γ Λ}
variable (a : ℕ → Counterexample n h M₀)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]

def κ (n : ℕ) : ℝ := gapCoeff (S := PLetter (n + 1)) (pFactor n)

theorem pFactor_pos (n : ℕ) : (1 : ℝ) ≤ pFactor n := by
  have hh : 1 ≤ pFactor n := by unfold pFactor diagonalMajorant; omega
  exact_mod_cast hh

open TracialMatrixQuotient ALTMatrixSmoothing CenterExactBoundedLift

theorem invariant_of_center_lifts (l : Filter ℕ)
    (A : ∀ i, Atoms (J i) (Fin ((a i).dim)))
    (hNear : ∀ (g : PLetter (n + 1)) (b : Bool) (f : ∀ i, J i → ℝ),
      (∀ i j, |f i j| ≤ 1) →
      ∃ v : ∀ i, J i → ℝ, Tendsto (fun i => norm₂ (dimensions a) i
        (conjMap (chosenGen (dimensions a) (family a (pLabel (n + 1))) g b i)
          (form (A i) (f i)) - form (A i) (v i))) l (𝓝 0)) :
    ExactCenterInvariant (dimensions a) A (family a (pLabel (n + 1))) l := by
  intro g b f hf
  obtain ⟨v, hv⟩ := hNear g b f hf
  exact exact_coefficient_lift (dimensions a) l A
    (chosenGen (dimensions a) (family a (pLabel (n + 1))) g b) f hf v hv

theorem exists_partition (Ω : Ultrafilter ℕ)
    (hk : Tendsto (fun i => (a i).k) Ω atTop) (hΩ : (Ω : Filter ℕ) ≤ atTop)
    (A : ∀ i, Atoms (J i) (Fin ((a i).dim)))
    (hInv : ExactCenterInvariant (dimensions a) A (family a (pLabel (n + 1))) Ω) :
    ∃ (R : ∀ i, Finset (J i)) (blocks : ∀ i, List (Finset (J i)))
      (label : ∀ i, J i → Option (Fin (blocks i).length)),
      Tendsto (fun i => mass (μ (A i)) (R i)) Ω (𝓝 0) ∧
      (∀ i x, label i x = none ↔ x ∈ R i) ∧
      (∀ i x j, label i x = some j ↔ x ∈ (blocks i).get j) ∧
      (∀ i j, Expands (μ (A i)) (fun F =>
        boundary (w (A i) (generatorMeasured (a i).unitary)) (cutBits F))
        (κ n / 64) ((blocks i).get j)) ∧
      Tendsto (fun i => ∑ j, boundary (w (A i) (generatorMeasured (a i).unitary))
        (fun x => decide (label i x = j))) Ω (𝓝 0) := by
  let _ (i : ℕ) : Nonempty (Fin ((a i).dim)) := ⟨⟨0, (a i).dim_pos⟩⟩
  let _ : Nontrivial (L2 (dimensions a) Ω) :=
    ALTTheorem24.completed_nontrivial (dimensions a) Ω (Eventually.of_forall fun i => (a i).dim_pos)
  have hκ : 0 < κ n := gapCoeff_pos (lt_of_lt_of_le zero_lt_one (pFactor_pos n))
  have hκ₁ : κ n ≤ 1 := gapCoeff_le_one (pFactor_pos n)
  obtain ⟨R, B, lab, hR, hnone, hsome, hex, hbound⟩ :=
    partition_of_invariant_center (dimensions a) A (family a (pLabel (n + 1)))
      Ω hΩ hκ hκ₁ (p_gap a Ω hk) hInv
  have he (i : ℕ) : w (A i) (generatorMeasured (a i).unitary) =
      w (A i) (fun p => (a i).unitary (pLabel (n + 1) p)) := walk_reindex (A i) (a i).unitary
  exact ⟨R, B, lab, hR, hnone, hsome, fun i j => by simpa only [he, family] using hex i j,
    by simpa only [he, family] using hbound⟩

end Papers.LowTotalDegree.BCSHalting.PrecisionCountersequencePartition
