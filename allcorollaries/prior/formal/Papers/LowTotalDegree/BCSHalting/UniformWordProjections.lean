module

public import Papers.LowTotalDegree.BCSHalting.UniformWordSigns
public import Papers.LowTotalDegree.BCSHalting.EffectiveMatrixSOS
import Mathlib.Tactic

/-! Any signed subfamily of orthogonal projections is a contraction.
This is the admissible test matrix for the blockwise worst-word estimate. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.UniformWordProjections

open Matrix Finset Cslib.BitString UniformWordSigns EffectiveMatrixSOS
open scoped BigOperators ComplexOrder Matrix.Norms.Frobenius

variable {n Y : Type} [Fintype n] [DecidableEq n] [Fintype Y]

structure Partition (q : Y → Matrix n n ℂ) : Prop where
  pos : ∀ y, (q y).PosSemidef
  idem : ∀ y, q y * q y = q y
  orth : ∀ y z, y ≠ z → q y * q z = 0
  sum_eq : ∑ y, q y = 1

noncomputable def weighted (q : Y → Matrix n n ℂ) (w : Y → ℝ) : Matrix n n ℂ :=
  ∑ y, w y • q y

theorem weighted_hermitian {q : Y → Matrix n n ℂ} (h : Partition q) (w : Y → ℝ) :
    (weighted q w).IsHermitian := by
  unfold Matrix.IsHermitian
  simp only [weighted, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, star_trivial,
    fun y => (h.pos y).isHermitian.eq]

theorem weighted_square {q : Y → Matrix n n ℂ} (h : Partition q) (w : Y → ℝ) :
    weighted q w * weighted q w = ∑ y, w y ^ 2 • q y := by
  classical
  unfold weighted
  rw [Matrix.sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [Matrix.mul_sum, sum_eq_single_of_mem y (mem_univ _)]
  · rw [smul_mul_assoc, mul_smul_comm, smul_smul, h.idem, pow_two]
  · intro z _ hz
    rw [smul_mul_assoc, mul_smul_comm, h.orth y z (Ne.symm hz), smul_zero, smul_zero]

theorem weighted_contraction {q : Y → Matrix n n ℂ} (h : Partition q)
    (w : Y → ℝ) (hw : ∀ y, w y ^ 2 ≤ 1) :
    (1 - (weighted q w)ᴴ * weighted q w).PosSemidef ∧
      (1 - weighted q w * (weighted q w)ᴴ).PosSemidef := by
  have hp : (∑ y, (1 - w y ^ 2) • q y).PosSemidef :=
    posSemidef_sum _ fun y _ => (h.pos y).smul (sub_nonneg.mpr (hw y))
  have he : 1 - weighted q w * weighted q w = ∑ y, (1 - w y ^ 2) • q y := by
    rw [weighted_square h, ← h.sum_eq]
    simp only [sub_smul, one_smul, sum_sub_distrib]
  rw [(weighted_hermitian h w).eq, he]
  exact ⟨hp, hp⟩

open Classical in
theorem selected_contraction {G : Type} {q : Y → Matrix n n ℂ} (h : Partition q)
    (pick : Y → G) (g : G) (σ : Y → Bool) :
    (1 - (selectedSum q pick g σ)ᴴ * selectedSum q pick g σ).PosSemidef ∧
      (1 - selectedSum q pick g σ * (selectedSum q pick g σ)ᴴ).PosSemidef := by
  let w (y : Y) := if pick y = g then signVal (σ y) else 0
  have he : selectedSum q pick g σ = weighted q w := by
    unfold selectedSum weighted
    apply sum_congr rfl
    intro y _
    by_cases hh : pick y = g <;> simp [w, hh]
  rw [he]
  refine weighted_contraction h w (fun y => ?_)
  by_cases hh : pick y = g <;> simp [w, hh, signVal_sq]

end Papers.LowTotalDegree.BCSHalting.UniformWordProjections
