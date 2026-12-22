module

public import Papers.LowTotalDegree.BCSHalting.BaseSpectralLayer
public import Papers.LowTotalDegree.BCSHalting.BaseSchmidtMismatch
import Mathlib.Tactic

/-! Matrix form of the spectral-cut integrals for the base game. The
finite threshold law yields the exact weighted expectation on cut
projections, including the rank normalization. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.BaseSpectralCutEstimate

open Matrix Finset BaseSpectralLayer BaseSchmidtMismatch SlofstraSixRows
open scoped BigOperators ComplexOrder Matrix.Norms.Frobenius

variable {n : Type} [Fintype n] [DecidableEq n]

def cut (S : Finset n) : Matrix n n ℂ := weight (bit S)

omit [Fintype n] in
theorem cut_empty : cut (∅ : Finset n) = 0 := by
  simp [cut, weight, bit]

omit [Fintype n] in
theorem cut_hermitian (S : Finset n) : (cut S)ᴴ = cut S := weight_hermitian _

theorem cut_idempotent (S : Finset n) : cut S * cut S = cut S := by
  simp only [cut, weight, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases hi : i ∈ S <;> simp [bit, hi]

private theorem frob_sq (M : Matrix n n ℂ) : ‖M‖ ^ 2 = ∑ i, ∑ j, Complex.normSq (M i j) := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp only [Real.rpow_two, Complex.sq_norm]
  · positivity

omit [Fintype n] in
private theorem bit_sq (S : Finset n) (j : n) : bit S j * bit S j = bit S j := by
  by_cases h : j ∈ S <;> simp [bit, h]

omit [Fintype n] in
private theorem bit_diff_sq (S : Finset n) (i j : n) :
    (bit S i - bit S j) * (bit S i - bit S j) = |bit S i - bit S j| := by
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> norm_num [bit, hi, hj]

theorem right_cut_sq (M : Matrix n n ℂ) (S : Finset n) :
    ‖M * cut S‖ ^ 2 = ∑ i, ∑ j, Complex.normSq (M i j) * bit S j := by
  rw [frob_sq]
  simp only [cut, weight, Matrix.mul_diagonal, Complex.normSq_mul, Complex.normSq_ofReal, bit_sq]

theorem commutator_cut_sq (M : Matrix n n ℂ) (S : Finset n) :
    ‖M * cut S - cut S * M‖ ^ 2 =
      ∑ i, ∑ j, Complex.normSq (M i j) * |bit S i - bit S j| := by
  rw [frob_sq]
  simp only [cut, weight, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (↑(bit S i) : ℂ) (M i j), ← mul_sub, ← Complex.ofReal_sub, Complex.normSq_mul,
    Complex.normSq_ofReal, bit_diff_sq, abs_sub_comm]

omit [DecidableEq n] in
private theorem average_double (a : Finset n → ℝ) (h : n → n → Finset n → ℝ)
    (f : n → n → ℝ) :
    (∑ S, a S * ∑ i, ∑ j, f i j * h i j S) = ∑ i, ∑ j, f i j * (∑ S, a S * h i j S) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun S _ => mul_left_comm _ _ _

/-- The right-weighted relator energy is unchanged by averaging the
spectral cut with its layer-cake weights. -/
theorem average_right_cut_sq (M : Matrix n n ℂ) (lam : n → ℝ)
    (T : Law (fun i => lam i ^ 2)) :
    (∑ S, T.mass S * ‖M * cut S‖ ^ 2) = ‖M * weight lam‖ ^ 2 := by
  simp_rw [right_cut_sq]
  rw [average_double, frob_sq]
  simp only [weight, Matrix.mul_diagonal, Complex.normSq_mul, Complex.normSq_ofReal,
    T.marginal, pow_two]

/-- Average commutator energy equals the weighted pairwise layer separation. -/
theorem average_commutator_cut_sq (M : Matrix n n ℂ) (lam : n → ℝ)
    (T : Law (fun i => lam i ^ 2)) :
    (∑ S, T.mass S * ‖M * cut S - cut S * M‖ ^ 2) =
      ∑ i, ∑ j, Complex.normSq (M i j) * |lam i ^ 2 - lam j ^ 2| := by
  simp_rw [commutator_cut_sq]
  rw [average_double]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg (Complex.normSq (M i j) * ·) (T.separation i j)

private theorem weighted_abs_diff_sq (M : Matrix n n ℂ) (lam : n → ℝ) :
    ‖M * weight lam - weight lam * M‖ ^ 2 =
      ∑ i, ∑ j, (‖M i j‖ * |lam i - lam j|) ^ 2 := by
  rw [frob_sq]
  simp only [weight, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (↑(lam i) : ℂ) (M i j), ← mul_sub, ← Complex.ofReal_sub, Complex.normSq_mul,
    Complex.normSq_ofReal, mul_pow, Complex.sq_norm, sq_abs, sq]
  ring

private theorem weighted_add_sq (M : Matrix n n ℂ) (lam : n → ℝ) :
    ‖M * weight lam + weight lam * M‖ ^ 2 =
      ∑ i, ∑ j, (‖M i j‖ * (lam i + lam j)) ^ 2 := by
  rw [frob_sq]
  simp only [weight, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (↑(lam i) : ℂ) (M i j), ← mul_add, ← Complex.ofReal_add, Complex.normSq_mul,
    Complex.normSq_ofReal, mul_pow, Complex.sq_norm, sq]
  ring

/-- The Cauchy--Schwarz estimate used in Step 4, on the same Schmidt
weights and with the manuscript's coefficient two for normalized unitaries. -/
theorem average_commutator_le (U : unitary (Matrix n n ℂ)) (lam : n → ℝ)
    (hnonneg : ∀ i, 0 ≤ lam i) (hnorm : ∑ i, lam i ^ 2 = 1)
    (T : Law (fun i => lam i ^ 2)) :
    (∑ S, T.mass S * ‖(U : Matrix n n ℂ) * cut S - cut S * U‖ ^ 2) ≤
      2 * ‖(U : Matrix n n ℂ) * weight lam - weight lam * U‖ := by
  let M : Matrix n n ℂ := U
  let f (ij : n × n) := ‖M ij.1 ij.2‖ * |lam ij.1 - lam ij.2|
  let g (ij : n × n) := ‖M ij.1 ij.2‖ * (lam ij.1 + lam ij.2)
  have hc := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (n × n)) f g
  simp only [Fintype.sum_prod_type] at hc
  change (∑ i, ∑ j, ‖M i j‖ * |lam i - lam j| * (‖M i j‖ * (lam i + lam j))) ≤
      Real.sqrt (∑ i, ∑ j, (‖M i j‖ * |lam i - lam j|) ^ 2) *
        Real.sqrt (∑ i, ∑ j, (‖M i j‖ * (lam i + lam j)) ^ 2) at hc
  rw [← weighted_abs_diff_sq, ← weighted_add_sq, Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at hc
  have hm : ‖weight lam‖ = 1 := by
    have hsq : ‖weight lam‖ ^ 2 = 1 := by
      rw [frobenius_eq_sqrt_trace, weight_hermitian, weight_trace_sq, hnorm, Real.sqrt_one, one_pow]
    nlinarith only [hsq, norm_nonneg (weight lam)]
  have hb : ‖M * weight lam + weight lam * M‖ ≤ 2 := by
    apply (norm_add_le _ _).trans
    rw [frobenius_unitary_mul U, frobenius_mul_unitary U, hm]
    norm_num
  rw [average_commutator_cut_sq]
  calc
    _ = ∑ i, ∑ j, ‖M i j‖ * |lam i - lam j| * (‖M i j‖ * (lam i + lam j)) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [← Complex.sq_norm, show lam i ^ 2 - lam j ^ 2 = (lam i - lam j) * (lam i + lam j) by
        ring, abs_mul, abs_of_nonneg (add_nonneg (hnonneg i) (hnonneg j))]
      ring
    _ ≤ _ := hc.trans (by rw [mul_comm 2]; exact mul_le_mul_of_nonneg_left hb (norm_nonneg _))

end Papers.LowTotalDegree.BCSHalting.BaseSpectralCutEstimate
