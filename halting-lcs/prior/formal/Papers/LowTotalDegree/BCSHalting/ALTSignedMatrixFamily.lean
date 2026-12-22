module

public import Papers.LowTotalDegree.BCSHalting.ALTMaximalBadFamily
public import Papers.LowTotalDegree.BCSHalting.WeightedCutSigns
import Mathlib.Tactic

/-! Sign sums of actual pairwise orthogonal projections are contractions. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTSignedMatrixFamily

open Matrix Finset Cslib.BitString ALTMaximalBadFamily ALTProjectionThreshold
open scoped ComplexOrder

variable {n I : Type} [Fintype n] [DecidableEq n] [Fintype I]

def signed (p : I → M n) (σ : I → Bool) : M n := ∑ i, signVal (σ i) • p i

def Contraction (X : M n) : Prop := (1 - Xᴴ * X).PosSemidef

omit [DecidableEq n] in
theorem signed_hermitian (p : I → M n) (hp : ∀ i, Proj (p i)) (σ : I → Bool) :
    (signed p σ)ᴴ = signed p σ := by
  simp only [signed, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, star_trivial,
    fun i => (hp i).1]

omit [DecidableEq n] in
theorem signed_square (p : I → M n) (hp : ∀ i, Proj (p i))
    (ho : ∀ i j, i ≠ j → p i * p j = 0) (σ : I → Bool) :
    signed p σ * signed p σ = ∑ i, p i := by
  classical
  unfold signed
  rw [Matrix.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum, sum_eq_single_of_mem i (mem_univ _)]
  · rw [smul_mul_assoc, mul_smul_comm, smul_smul, (hp i).2, ← pow_two, signVal_sq, one_smul]
  · intro j _ hne
    rw [smul_mul_assoc, mul_smul_comm, ho i j hne.symm, smul_zero, smul_zero]

omit [DecidableEq n] in
theorem total_proj (p : I → M n) (hp : ∀ i, Proj (p i))
    (ho : ∀ i j, i ≠ j → p i * p j = 0) :
    Proj (∑ i, p i) := by
  classical
  constructor
  · simp only [Matrix.conjTranspose_sum, fun i => (hp i).1]
  · rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.sum_mul, Finset.sum_eq_single_of_mem j (mem_univ _)]
    · exact (hp j).2
    · intro i _ hij
      exact ho i j hij

theorem contraction (p : I → M n) (hp : ∀ i, Proj (p i))
    (ho : ∀ i j, i ≠ j → p i * p j = 0) (σ : I → Bool) :
    Contraction (signed p σ) := by
  have hS := total_proj p hp ho
  obtain ⟨ha, hb⟩ := complement_projection _ hS.1 hS.2
  unfold Contraction
  rw [signed_hermitian p hp, signed_square p hp ho]
  exact projection_pos _ ha hb

end Papers.LowTotalDegree.BCSHalting.ALTSignedMatrixFamily
