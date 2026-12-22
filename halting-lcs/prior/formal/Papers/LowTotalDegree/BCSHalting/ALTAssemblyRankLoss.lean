module
public import Papers.LowTotalDegree.BCSHalting.ALTClassAlgebra
import Mathlib.Tactic

/-! The trace lost in passing from a retained block to its common-rank
class frame sums without any dependence on the number of blocks. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTAssemblyRankLoss

open Matrix Finset Round ALTClassFrames ALTClassAlgebra ALTProjectionThreshold
open scoped BigOperators Matrix.Norms.Frobenius ComplexOrder

variable {d C : Type} [Fintype d] [DecidableEq d] [Fintype C] [DecidableEq C]
variable (n r : C → ℕ)
local notation "M" => Matrix d d ℂ

omit [DecidableEq d] [DecidableEq C] in
theorem support_trace (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ)
    (hg : Gram n r V) :
    (support n r V).trace.re = ∑ c, (n c : ℝ) * r c := by
  unfold support units
  simp only [Matrix.trace_sum, Complex.re_sum]
  apply sum_congr rfl
  intro c _
  have h (j : Fin (n c)) : ((V c j * (V c j)ᴴ).trace).re = (r c : ℝ) := by
    rw [Matrix.trace_mul_comm, hg.1, Matrix.trace_one, Fintype.card_fin, Complex.natCast_re]
  simp_rw [h]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

omit [DecidableEq d] [DecidableEq C] in
theorem rank_loss (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ)
    (hg : Gram n r V) (P : ∀ c, Fin (n c) → M) (ε : ℝ)
    (hLoss : ∀ c j, (P c j).trace.re - (r c : ℝ) ≤ ε * (P c j).trace.re) :
    ((∑ c, ∑ j, P c j) - support n r V).trace.re ≤
      ε * (∑ c, ∑ j, P c j).trace.re := by
  have htrace : (support n r V).trace.re = ∑ c, ∑ _ : Fin (n c), (r c : ℝ) := by
    rw [support_trace n r V hg]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Matrix.trace_sub, Complex.sub_re, htrace]
  simp only [Matrix.trace_sum, Complex.re_sum, ← sum_sub_distrib, mul_sum]
  exact sum_le_sum fun c _ => sum_le_sum fun j _ => hLoss c j

omit [DecidableEq d] in
theorem rank_nonzero_of_proj_ne_zero (Q : M) (hQ : IsProj Q) (hne : Q ≠ 0) :
    NeZero Q.rank := by
  obtain ⟨J, _, hC⟩ := ALTCornerGapFrame.exists_rank_frame Q hQ
  refine ⟨fun h => hne ?_⟩
  have hEmpty : IsEmpty (Fin Q.rank) := by rw [h]; infer_instance
  rw [← hC]
  ext a b
  simp [Matrix.mul_apply]

end Papers.LowTotalDegree.BCSHalting.ALTAssemblyRankLoss
