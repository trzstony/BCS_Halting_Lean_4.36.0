module

public import Papers.LowTotalDegree.BCSHalting.ALTClassFrames
import Mathlib.Tactic

/-! The common-rank class support sits inside the sum of the retained
physical projections. Compressing to the larger support does not
change the subsequent compression to the common-rank support. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTClassCoverage

open Matrix Round ALTClassFrames

variable {d C : Type} [Fintype d] [Fintype C] [DecidableEq C]
variable (n r : C → ℕ)
local notation "M" => Matrix d d ℂ

omit [DecidableEq C] in
theorem cover_support (P : Slot n → M) (_hP : ∀ i, IsProj (P i))
    (hOrth : ∀ i j, i ≠ j → P i * P j = 0)
    (V : ∀ c, Fin (n c) → Matrix d (Fin (r c)) ℂ)
    (hV : ∀ c j, P ⟨c, j⟩ * V c j = V c j) :
    (∑ i, P i) * support n r V = support n r V := by
  have hs (c : C) (j : Fin (n c)) : (∑ i, P i) * V c j = V c j := by
    rw [Matrix.sum_mul, Finset.sum_eq_single_of_mem ⟨c, j⟩ (Finset.mem_univ _)]
    · exact hV c j
    · intro a _ ha
      rw [← hV c j, ← Matrix.mul_assoc, hOrth _ _ ha, Matrix.zero_mul]
  simp only [support, units, Matrix.mul_sum, ← Matrix.mul_assoc, hs]

theorem compress_nested (P Q X : M) (hP : IsProj P) (hQ : IsProj Q) (hPQ : P * Q = Q) :
    Q * (P * X * P) * Q = Q * X * Q := by
  have hQP : Q * P = Q := by
    simpa only [Matrix.conjTranspose_mul, hP.1, hQ.1] using congrArg Matrix.conjTranspose hPQ
  rw [← Matrix.mul_assoc Q, ← Matrix.mul_assoc Q P X, hQP, Matrix.mul_assoc (Q * X), hPQ]

end Papers.LowTotalDegree.BCSHalting.ALTClassCoverage
