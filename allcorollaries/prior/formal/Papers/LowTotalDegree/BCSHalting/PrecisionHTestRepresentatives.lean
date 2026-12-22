module

public import Papers.LowTotalDegree.BCSHalting.PrecisionHNormalization
public import Papers.LowTotalDegree.BCSHalting.TracialInternalHermitian
import Mathlib.Tactic

/-! A rank-coordinate contraction lift of a nonzero scalar multiple
supplies the representative interface for H-centralizer normalization. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionHTestRepresentatives

open Turing Filter Matrix MatrixMachineWitness PrecisionFiniteCompiler PrecisionCountersequence
open PrecisionSelectedKills PrecisionKilledComponent PrecisionColumnLocal
open PrecisionHSelected PrecisionHRootConjugation PrecisionHNormalization
open CenterSignRounding CornerCoordinateMatrix CornerWordTransport TracialMatrixQuotient

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
variable {n : ℕ} {h : Bounds n} {M₀ : TM0.Machine Γ Λ}
variable (a : ℕ → Counterexample n h M₀) (l : Filter ℕ)
variable {J Y : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  [∀ i, Fintype (Y i)]
variable (A : ∀ i, Atoms (J i) (Fin (N a i))) (s : (i : ℕ) → Y i → J i → Bool)
variable (C : Component a l A s)
variable (H : ∀ i, HGen n → CornerUnitary (cut a l A s C i))

set_option synthInstance.maxHeartbeats 280000 in
-- Resolve the algebra of the dependent tracial quotient.
set_option maxHeartbeats 1000000 in
-- Use the explicit scalar map when cancelling the nonzero contraction scaling.
omit [∀ i, Fintype (Y i)] in
theorem of_scaled_lift
    (hLift : ∀ x ∈ commutant a l A s C H,
      ∃ (k : ℂ) (_ : k ≠ 0) (X : ∀ i, Test (cut a l A s C i)) (Z : BSeq (dims a l A s C)),
        q _ l Z = algebraMap ℂ (CornerRing a l A s C) k * x ∧
          ∀ i, Z.val i = coords (C.coords i) (X i).val) :
    HasTestRepresentatives a l A s C H := by
  intro x hx
  obtain ⟨k, hk, X, Z, he, hZ⟩ := hLift x hx
  let α := algebraMap ℂ (CornerRing a l A s C)
  change q _ l Z = α k * x at he
  refine ⟨α k⁻¹, X, Z, fun y => Algebra.commute_algebraMap_right k⁻¹ y, ?_, hZ, ?_⟩
  · have hmul : α k⁻¹ * α k = 1 := by rw [← α.map_mul, inv_mul_cancel₀ hk, α.map_one]
    rw [he, ← mul_assoc, hmul, one_mul]
  · intro j
    rw [he]
    have hx' : Commute (Himage a l A s C H j) x :=
      (Subring.mem_centralizer_iff.mp hx) _ ⟨j, rfl⟩
    exact (Algebra.commute_algebraMap_right k (Himage a l A s C H j)).mul_right hx'

end Papers.LowTotalDegree.BCSHalting.PrecisionHTestRepresentatives
