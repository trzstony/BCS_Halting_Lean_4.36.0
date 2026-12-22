module

public import Papers.LowTotalDegree.BCSHalting.CenterRankClassInternal
public import Papers.LowTotalDegree.BCSHalting.PrecisionAmbientCenterPartition
import Mathlib.Tactic

/-! The internal rank-class presentation of the actual ambient H
commutant implies invariance of the real center under literal verifier P. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionRankClassCenter
open Turing Filter Matrix MatrixMachineWitness MatrixGroupGeneration MatrixSOSKazhdanInputs
open PrecisionCountersequence PrecisionCountersequenceGaps PrecisionCountersequenceAction
open PrecisionAmbientCenter PrecisionAmbientCenterPartition
open CenterRankClassInternal CenterTracialPartition
open scoped Topology Matrix.Norms.Frobenius

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
variable {n : ℕ} {h : PrecisionFiniteCompiler.Bounds n} {M₀ : TM0.Machine Γ Λ}
variable (a : ℕ → Counterexample n h M₀) (l : Filter ℕ)
variable (hk : Tendsto (fun i => (a i).k) l atTop)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (s r : ∀ i, J i → ℕ) [∀ i j, NeZero (s i j)]
variable (T : ∀ i : ℕ, Matrix (Σ j : J i, Fin (s i j) × Fin (r i j))
  (Σ j : J i, Fin (s i j) × Fin (r i j)) ℂ ≃⋆ₐ[ℂ] Matrix (Fin ((a i).dim)) (Fin ((a i).dim)) ℂ)

set_option synthInstance.maxHeartbeats 240000 in
-- Resolve the actual tracial quotient and its commutant.
theorem invariant_from_internal_model
    (hInt : HasInternalRankModel (dimensions a) s r T l
      (hCommutant (matrixRepresentation l a hk))) :
    ExactCenterInvariant (dimensions a) (A (dimensions a) s r T) (family a (pLabel (n + 1))) l := by
  apply invariant_of_internal_twirl a l hk (A (dimensions a) s r T) (V (dimensions a) s r T)
  · exact form_central (dimensions a) s r T l _ hInt
  · exact unit_mem_internal (dimensions a) s r T l _ hInt
  · exact twirl_from_internal (dimensions a) s r T l _ hInt

end Papers.LowTotalDegree.BCSHalting.PrecisionRankClassCenter
