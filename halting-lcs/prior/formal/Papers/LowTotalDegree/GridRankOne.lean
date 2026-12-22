module

public import Papers.LowTotalDegree.GridMaskMass
public import Papers.LowTotalDegree.RevisedTensor.DilationGrouping
import Mathlib.Tactic

/-! Interpret the pair discrepancy norm exactly as the independent double
draw on a rank-one input. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset RevisedTensor
open scoped BigOperators

variable {H S : Type*} [Fintype H]

/-- A rank-one lifted matrix of squared mass parameter p. -/
noncomputable def liftedRankOne (p : ℝ) (u : H → ℂ) : Matrix H H ℂ :=
  of fun i j => (√p : ℂ) * u i * star (u j)

open scoped Classical in
/-- Exact identification of L in the “two errors relative to a table” argument.
The two independent fine outcomes have masses `|u_i|²` and `|u_j|²`.
The slot labels may come from the same point without being identified. -/
theorem rank_one_exclusive_mass {p : ℝ} (hp : 0 ≤ p)
    (u : H → ℂ) (L R : H → S) :
    rectSquare (disagreeMask L (liftedRankOne p u) - disagreeMask R (liftedRankOne p u)) =
      p * ∑ j, ∑ i, if (L i = L j) ≠ (R i = R j) then
        Complex.normSq (u i) * Complex.normSq (u j) else 0 := by
  classical
  rw [rectSquare_entries]
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  have hu : Complex.normSq (liftedRankOne p u i j) =
      p * (Complex.normSq (u i) * Complex.normSq (u j)) := by
    simp only [liftedRankOne, Matrix.of_apply, Complex.normSq_mul, Complex.star_def,
      Complex.normSq_conj, Complex.normSq_ofReal, Real.mul_self_sqrt hp, mul_assoc]
  by_cases hl : L i = L j <;> by_cases hr : R i = R j <;>
    simp [disagreeMask, mismatch, hl, hr, hu]

end Papers.LowTotalDegree.Grid
