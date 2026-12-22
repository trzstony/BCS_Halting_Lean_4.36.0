module

public import Papers.LowTotalDegree.BCSHalting.ALTSpectralCoarea
public import Papers.LowTotalDegree.BCSHalting.BaseSpectralCutEstimate
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic

/-! The finite interval coarea applied to the genuine Hilbert--Schmidt
energy of commutators with complex unitaries. No simultaneous
diagonalizability of the unitaries is required. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTMatrixCoarea

open Matrix Finset Unitary
open ALTSpectralCoarea SlofstraSixRows
open scoped Matrix.Norms.Frobenius

variable {n k : Type} [Fintype n] [DecidableEq n] [Fintype k]

def energy (U : k → unitary (Matrix n n ℂ)) (X : Matrix n n ℂ) : ℝ :=
  ∑ g, ‖(U g : Matrix n n ℂ) * X - X * U g‖ ^ 2

def weights (U : k → unitary (Matrix n n ℂ)) (x : n × n) : ℝ :=
  ∑ g, Complex.normSq ((U g : Matrix n n ℂ) x.1 x.2)

theorem weights_nonneg (U : k → unitary (Matrix n n ℂ)) (x : n × n) : 0 ≤ weights U x :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

private theorem diag_sq (M : Matrix n n ℂ) (v : n → ℝ) :
    ‖M * BaseSchmidtMismatch.weight v - BaseSchmidtMismatch.weight v * M‖ ^ 2 =
      ∑ i, ∑ j, Complex.normSq (M i j) * (v i - v j)^2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp only [Real.rpow_two, Complex.sq_norm, BaseSchmidtMismatch.weight,
      Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro m _
    rw [mul_comm (↑(v l) : ℂ) (M l m), ← mul_sub, ← Complex.ofReal_sub, Complex.normSq_mul,
      Complex.normSq_ofReal]
    ring
  · positivity

theorem diagonal_energy (U : k → unitary (Matrix n n ℂ)) (v : n → ℝ) :
    energy U (BaseSchmidtMismatch.weight v) = quadratic (weights U) v := by
  unfold energy quadratic weights
  simp_rw [diag_sq]
  simp only [Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem cut_energy (U : k → unitary (Matrix n n ℂ)) (S : Finset n) :
    energy U (BaseSpectralCutEstimate.cut S) = boundary (weights U) S := by
  unfold energy boundary weights
  simp_rw [BaseSpectralCutEstimate.commutator_cut_sq]
  simp only [Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem row_sum (u : unitary (Matrix n n ℂ)) (i : n) :
    ∑ j, Complex.normSq ((u : Matrix n n ℂ) i j) = 1 := by
  have he : (u : Matrix n n ℂ) * (u : Matrix n n ℂ)ᴴ = 1 := Unitary.coe_mul_star_self u
  have h := congrArg (fun M : Matrix n n ℂ => (M i i).re) he
  change ((∑ j, (u : Matrix n n ℂ) i j * star ((u : Matrix n n ℂ) i j))).re = _ at h
  simpa only [Matrix.one_apply_eq, Complex.re_sum, Complex.star_def, Complex.mul_conj,
    Complex.ofReal_re, Complex.one_re] using h

theorem col_sum (u : unitary (Matrix n n ℂ)) (j : n) :
    ∑ i, Complex.normSq ((u : Matrix n n ℂ) i j) = 1 := by
  have he : (u : Matrix n n ℂ)ᴴ * (u : Matrix n n ℂ) = 1 := Unitary.coe_star_mul_self u
  have h := congrArg (fun M : Matrix n n ℂ => (M j j).re) he
  change ((∑ i, star ((u : Matrix n n ℂ) i j) * (u : Matrix n n ℂ) i j)).re = _ at h
  simp only [Matrix.one_apply_eq, Complex.re_sum, Complex.one_re] at h
  calc
    _ = ∑ i, (star ((u : Matrix n n ℂ) i j) * (u : Matrix n n ℂ) i j).re := by
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    _ = _ := h

theorem weights_row (U : k → unitary (Matrix n n ℂ)) (i : n) :
    ∑ j, weights U (i,j) = Fintype.card k := by
  unfold weights
  rw [Finset.sum_comm]
  simp_rw [row_sum]
  simp

theorem weights_col (U : k → unitary (Matrix n n ℂ)) (j : n) :
    ∑ i, weights U (i,j) = Fintype.card k := by
  unfold weights
  rw [Finset.sum_comm]
  simp_rw [col_sum]
  simp

theorem activeMass_le_total (U : k → unitary (Matrix n n ℂ)) (v : n → ℝ) (a : ℝ) :
    activeMass (weights U) v a ≤ (Fintype.card k : ℝ) * Fintype.card n := by
  unfold activeMass
  calc
    _ ≤ ∑ x, weights U x := Finset.sum_le_sum fun x _ => by
      unfold supportWeight
      split
      · rfl
      · exact weights_nonneg U x
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp [weights_row, mul_comm]

/-- Diagonal form of the actual unnormalized matrix coarea estimate. -/
theorem exists_diagonal_threshold (U : k → unitary (Matrix n n ℂ)) (v : n → ℝ)
    (a b : ℝ) (hab : a < b) :
    ∃ s, a < s ∧ s ≤ b ∧
      (b-a) * energy U (BaseSpectralCutEstimate.cut (ALTSpectralCoarea.cut v s)) ≤
        √((Fintype.card k : ℝ) * Fintype.card n) *
          √(energy U (BaseSchmidtMismatch.weight v)) := by
  obtain ⟨s, ha, hb, hs⟩ := exists_threshold (weights U) (weights_nonneg U) v a b hab
  refine ⟨s, ha, hb, ?_⟩
  rw [diagonal_energy, cut_energy]
  exact hs.trans (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (activeMass_le_total U v a)) (Real.sqrt_nonneg _))

end Papers.LowTotalDegree.BCSHalting.ALTMatrixCoarea
