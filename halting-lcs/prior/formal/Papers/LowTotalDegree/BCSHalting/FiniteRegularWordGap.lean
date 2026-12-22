module

public import Papers.LowTotalDegree.BCSHalting.PolarCornerError
public import Papers.LowTotalDegree.BCSHalting.HaltingMarkerRepresentation

/-! A nonidentity image in a finite group gives the exact marked-word
distance used to make the finite-quotient promise disjoint. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.FiniteRegularWordGap

open Matrix SlofstraSixRows PolarCornerError HaltingMarkerRepresentation
open scoped Matrix.Norms.Frobenius

variable {Q : Type} [Group Q] [Fintype Q] [DecidableEq Q]

theorem regular_trace_zero {g : Q} (hg : g ≠ 1) :
    Matrix.trace ((leftRegular g).permMatrix ℂ) = 0 := by
  rw [Matrix.trace_permutation]
  have he : Function.fixedPoints (leftRegular g) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x h
    change g * x = x at h
    exact hg (mul_right_cancel (h.trans (one_mul x).symm))
  rw [he, Set.ncard_empty, Nat.cast_zero]

theorem regular_word_distance {g : Q} (hg : g ≠ 1) :
    ‖(leftRegular g).permMatrix ℂ - (1 : Matrix Q Q ℂ)‖ /
      Real.sqrt (Fintype.card Q : ℝ) = Real.sqrt 2 := by
  let p := leftRegular g
  let A := p.permMatrix ℂ
  have hA : Aᴴ * A = 1 := by
    rw [show A = p.permMatrix ℂ from rfl, Matrix.conjTranspose_permMatrix,
      ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]
  have hB : ‖(1 : Matrix Q Q ℂ)‖ ^ 2 = Fintype.card Q := by
    rw [norm_sq_gram, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.trace_one,
      Complex.natCast_re]
  have hA' : ‖A‖ ^ 2 = Fintype.card Q := by
    rw [norm_sq_gram, hA, Matrix.trace_one, Complex.natCast_re]
  have ht : Matrix.trace A = 0 := regular_trace_zero hg
  have hD : ‖A - 1‖ ^ 2 = 2 * (Fintype.card Q : ℝ) := by
    rw [square_difference, hB, hA', Matrix.conjTranspose_one, Matrix.one_mul, ht, Complex.zero_re]
    ring
  have hn : (0 : ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos
  change ‖A - 1‖ / _ = _
  have hpos : 0 ≤ ‖A - 1‖ / Real.sqrt (Fintype.card Q : ℝ) := by positivity
  rw [← Real.sqrt_sq hpos, div_pow, hD, Real.sq_sqrt hn.le, mul_div_cancel_right₀ _ hn.ne']

end Papers.LowTotalDegree.BCSHalting.FiniteRegularWordGap
