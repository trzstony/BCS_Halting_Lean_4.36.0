module

public import Papers.LowTotalDegree.BCSHalting.TracialMatrixQuotient
import Mathlib.Tactic

/-! Coordinate normalized trace is Lipschitz for the metric used in the
tracial quotient. In particular an operator-bounded family has bounded
trace values, even with varying finite dimensions. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialCoordinateTrace

open Matrix Finset TracialMatrixQuotient
open scoped Matrix.Norms.Frobenius ComplexOrder

variable {ι : Type} (dim : ι → ℕ)

def τ (i : ι) (A : M dim i) : ℂ := A.trace / (dim i : ℂ)

theorem trace_norm_bound {n : Type} [Fintype n] (A : Matrix n n ℂ) :
    ‖A.trace‖ ≤ Real.sqrt (Fintype.card n : ℝ) * ‖A‖ := by
  classical
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset n)
    (fun _ => 1) (fun i => ‖A i i‖)
  have hd : ∑ i, ‖A i i‖ ^ 2 ≤ ∑ i, ∑ j, ‖A i j‖ ^ (2 : ℕ) :=
    Finset.sum_le_sum fun i _ =>
      Finset.single_le_sum (fun j _ => sq_nonneg ‖A i j‖) (Finset.mem_univ i)
  calc
    _ ≤ ∑ i, ‖A i i‖ := norm_sum_le _ _
    _ ≤ Real.sqrt (Fintype.card n : ℝ) * Real.sqrt (∑ i, ‖A i i‖ ^ 2) := by
      simpa only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] using hcs
    _ ≤ Real.sqrt (Fintype.card n : ℝ) * ‖A‖ := by
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
      simp_rw [Real.rpow_two]
      exact Real.sqrt_le_sqrt hd

theorem τ_norm_le (i : ι) (A : M dim i) : ‖τ dim i A‖ ≤ norm₂ dim i A := by
  rw [τ, norm_div, Complex.norm_natCast]
  have h := trace_norm_bound A
  rw [Fintype.card_fin] at h
  by_cases hn : dim i = 0
  · simp [hn, norm₂]
  · have hpos : 0 < Real.sqrt (dim i : ℝ) :=
      Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hn)
    calc
      _ ≤ Real.sqrt (dim i : ℝ) * ‖A‖ / (dim i : ℝ) :=
        div_le_div_of_nonneg_right h (Nat.cast_nonneg _)
      _ = Real.sqrt (dim i : ℝ) * ‖A‖ / (Real.sqrt (dim i : ℝ) * Real.sqrt (dim i : ℝ)) :=
        congrArg (fun t : ℝ => Real.sqrt (dim i : ℝ) * ‖A‖ / t)
          (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
      _ = norm₂ dim i A := mul_div_mul_left _ _ hpos.ne'

theorem norm₂_one_le (i : ι) : norm₂ dim i 1 ≤ 1 := by
  rw [norm₂, SlofstraSixRows.frobenius_eq_sqrt_trace, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.trace_one, Complex.natCast_re, Fintype.card_fin]
  exact div_le_one_of_le₀ le_rfl (Real.sqrt_nonneg _)

theorem bounded_norm₂ (A : BSeq dim) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ i, norm₂ dim i (A.val i) ≤ K := by
  obtain ⟨K, hK, hA⟩ := A.property
  refine ⟨K, hK, fun i => ?_⟩
  have h := (norm₂_mul_bounds dim i _ _ (hA i 1)).1
  rw [mul_one] at h
  exact h.trans (mul_le_of_le_one_right hK (norm₂_one_le dim i))

theorem τ_sub (i : ι) (A B : M dim i) : τ dim i (A - B) = τ dim i A - τ dim i B := by
  rw [τ, τ, τ, Matrix.trace_sub, sub_div]

theorem τ_add (i : ι) (A B : M dim i) : τ dim i (A + B) = τ dim i A + τ dim i B := by
  rw [τ, τ, τ, Matrix.trace_add, add_div]

theorem τ_mul_comm (i : ι) (A B : M dim i) : τ dim i (A * B) = τ dim i (B * A) := by
  rw [τ, τ, Matrix.trace_mul_comm]

theorem τ_conjTranspose (i : ι) (A : M dim i) :
    τ dim i Aᴴ = star (τ dim i A) := by
  rw [τ, τ, Matrix.trace_conjTranspose, star_div₀, star_natCast]

theorem τ_one (i : ι) (hi : 0 < dim i) : τ dim i 1 = 1 := by
  rw [τ, Matrix.trace_one, Fintype.card_fin]
  exact div_self (by exact_mod_cast hi.ne')

theorem τ_star_mul_self_re (i : ι) (A : M dim i) :
    (τ dim i (Aᴴ * A)).re = norm₂ dim i A ^ 2 := by
  have h := (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self A).trace_nonneg).1
  rw [τ, Complex.div_natCast_re, norm₂, div_pow, SlofstraSixRows.frobenius_eq_sqrt_trace,
    Real.sq_sqrt h, Real.sq_sqrt (Nat.cast_nonneg _)]

end Papers.LowTotalDegree.BCSHalting.TracialCoordinateTrace
