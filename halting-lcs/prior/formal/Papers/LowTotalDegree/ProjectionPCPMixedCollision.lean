module

public import Papers.LowTotalDegree.ProjectionPCPCollisionTransfer
public import Papers.LowTotalDegree.BCSHalting.RecoveryDistance
import Mathlib.Tactic

/-! The mixed-state form of polynomial detection. A single joint
outcome law is used across all tested parameters; the measurements
are not altered or allowed to depend on that parameter. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPMixedCollision

open Matrix Polynomial Finset Cslib.Quantum
open BCSHalting RecoveryDistance
open ProjectionPCPCollisionTransfer
open scoped BigOperators ComplexOrder Kronecker

variable {F : Type} [Field F]
variable {ι κ A B : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable [Fintype A] [Fintype B]
local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ

theorem prob_polynomial_collision {ρ : Density} (hρ : ρ.PosSemidef)
    (M : POVM A ι) (N : POVM B κ) (u : Finset F) (hu : u.Nonempty)
    (p : A → F[X]) (q : B → F[X]) (d : ℕ)
    (hp : ∀ a, (p a).natDegree ≤ d) (hq : ∀ b, (q b).natDegree ≤ d) (hRoom : 2 * d ≤ u.card) :
    MixedBlock.prob ρ M N (fun a b => p a ≠ q b) ≤
      2 * (𝔼 t ∈ u, MixedBlock.prob ρ M N (fun a b => (p a).eval t ≠ (q b).eval t)) := by
  classical
  let weight (a : A) (b : B) := ((M.effect a ⊗ₖ N.effect b) * ρ).trace.re
  have hColl := transfer_eval_mismatches u hu p q d hp hq hRoom weight
    (pair_mass_nonneg hρ M N)
  have hEq : MixedBlock.prob ρ M N (fun a b => p a ≠ q b) =
      ∑ a, ∑ b, if p a ≠ q b then weight a b else 0 := by
    unfold MixedBlock.prob
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases h : p a ≠ q b <;> simp [h, weight]
  rw [hEq]
  apply hColl.trans
  refine le_of_eq (congrArg (fun x : ℝ => 2 * x) ?_)
  simp only [evalMismatch, Finset.mul_expect]
  simp_rw [← Finset.expect_sum_comm]
  apply Finset.expect_congr rfl
  intro t _
  unfold MixedBlock.prob
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp [weight]

end Papers.LowTotalDegree.ProjectionPCPMixedCollision
