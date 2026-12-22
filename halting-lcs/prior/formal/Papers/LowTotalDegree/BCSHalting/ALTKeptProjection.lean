module

public import Papers.LowTotalDegree.BCSHalting.ALTAssemblyRankLoss
public import Papers.LowTotalDegree.BCSHalting.ALTDiagonalPowerDecay
import Mathlib.Tactic

/-! The projection onto nonzero surviving rectangles loses exactly the
trace of the deleted blocks, even if the original partition had zero blocks. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTKeptProjection

open Matrix Round ALTAssemblyRankLoss ALTDiagonalPowerDecay
open scoped ComplexOrder

variable {I d : Type} [Fintype I] [DecidableEq I] [Fintype d] [DecidableEq d]
local notation "M" => Matrix d d ℂ
variable (P : I → Matrix d d ℂ) (deleted : Finset I)

def kept : Finset I := by
  classical
  exact Finset.univ.filter fun i => i ∉ deleted ∧ P i ≠ 0

omit [DecidableEq d] in
theorem retained_sum :
    (∑ i ∈ kept P deleted, P i) = ∑ i ∈ deletedᶜ, P i := by
  classical
  have hs : kept P deleted = deletedᶜ.filter fun i => P i ≠ 0 := by
    ext i
    simp only [kept, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
  rw [hs, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : P i = 0 <;> simp [h]

theorem retained_trace_loss (hP : ∀ i, IsProj (P i)) (hSum : (∑ i, P i) = 1) :
    (1 - ∑ i ∈ kept P deleted, P i).trace.re = ∑ i ∈ deleted, ((P i).rank : ℝ) := by
  rw [retained_sum]
  have hs : (∑ i ∈ deleted, P i) + (∑ i ∈ deletedᶜ, P i) = 1 := by
    rw [Finset.sum_add_sum_compl, hSum]
  have he : 1 - (∑ i ∈ deletedᶜ, P i) = ∑ i ∈ deleted, P i := sub_eq_of_eq_add (by rw [hs])
  rw [he, Matrix.trace_sum, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [trace_rank_of_proj _ (hP i), Complex.natCast_re]

omit [DecidableEq d] in
theorem retained_isProj (hP : ∀ i, IsProj (P i))
    (hOrth : ∀ i j, i ≠ j → P i * P j = 0) : IsProj (∑ i ∈ kept P deleted, P i) := by
  classical
  constructor
  · rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun i _ => (hP i).1
  · rw [Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Matrix.mul_sum, Finset.sum_eq_single_of_mem i hi]
    · exact (hP i).2
    · intro j _ h
      exact hOrth i j h.symm

end Papers.LowTotalDegree.BCSHalting.ALTKeptProjection
