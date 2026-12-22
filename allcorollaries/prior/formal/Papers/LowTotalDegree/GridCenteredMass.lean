module

public import Papers.LowTotalDegree.RevisedTensor.OuterVector
public import Papers.LowTotalDegree.RevisedTensor.OuterError
import Mathlib.Tactic

/-! The squared norm used to center the checked outer fraction is exactly
the state-relative covariance pairing, including after the real rotation. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset RevisedTensor
open scoped MatrixOrder ComplexOrder BigOperators Kronecker

variable {N I H Q A : Type*}
  [Fintype N] [Fintype I] [Fintype H] [Fintype Q] [Fintype A]

omit [Fintype Q] [Fintype A] in
/-- Norm of the appended list, with no normalization or inequality. -/
theorem appended_mass_eq_trace (U : H → Matrix N N ℂ) (Z : I → Matrix N N ℂ)
    (K : Matrix N N ℂ) (hK : K.IsHermitian) (hZ : ∀ i, (Z i).IsHermitian) :
    (∑ h, ∑ i, rectSquare (U h * K * Z i)) =
      (K * (∑ h, (U h)ᴴ * U h) * K * (∑ i, Z i * Z i)).trace.re := by
  let B := ∑ i, Z i * Z i
  let A := ∑ h, (U h)ᴴ * U h
  have he (h : H) : (∑ i, rectSquare (U h * K * Z i)) =
      (U h * K * B * K * (U h)ᴴ).trace.re := by
    have hh := right_gram_collapse (U h * K) (fun i => (Z i)ᴴ)
    simpa only [Matrix.conjTranspose_conjTranspose, (hZ _).eq, Matrix.conjTranspose_mul,
      hK.eq, Matrix.mul_assoc, B] using hh
  rw [show (∑ h, ∑ i, rectSquare (U h * K * Z i)) =
      ∑ h, (K * B * K * ((U h)ᴴ * U h)).trace.re by
    refine sum_congr rfl fun h _ => ?_
    rw [he, show U h * K * B * K * (U h)ᴴ = U h * (K * B * K * (U h)ᴴ) by
      simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]]
  simp only [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum]
  change (K * B * K * A).trace.re = (K * A * K * B).trace.re
  rw [show K * B * K * A = (K * B) * (K * A) by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

omit [Fintype H] in
/-- Turning the state-relative pairing into the checked product norm
retains the actual path multiplicities and diagonalizes in a real basis. -/
theorem checked_covarianceGram_eq_mass [DecidableEq I]
    (e : I → Matrix N N ℂ) (he : ∀ i, (e i).IsHermitian)
    (hexp : ∀ X : Matrix N N ℂ, (∑ i, (X * e i).trace • e i) = X)
    (p : Q → ℝ) (L : Q → A → Matrix N N ℂ) (K R : Matrix N N ℂ)
    (hK : K.IsHermitian) (P : Matrix I I ℂ) (hP : P ∈ realCovariance I)
    (U : Matrix I I ℂ) (hU : ∀ i j, (U i j).im = 0) (hUr : U * Uᴴ = 1) (n : ℕ) :
    let W := covarianceColumn e P
    let Y := listGram e (checkedListPower p L (fun z : I × I => W z.1 * R * W z.2) n)
    let Z := rotateList U W
    covGram e K Y P =
      ∑ j : (CheckPath Q A Unit n × (I × I)), ∑ i,
        rectSquare (checkAlong p L n j.1 (Z j.2.1 * R * Z j.2.2) * K * Z i) := by
  classical
  let H := CheckPath Q A Unit n
  let D := (1 : Matrix H H ℂ) ⊗ₖ (U ⊗ₖ U)
  let W := covarianceColumn e P
  let Z := rotateList U W
  let V (z : H × (I × I)) := checkAlong p L n z.1 (W z.2.1 * R * W z.2.2)
  let V' (z : H × (I × I)) := checkAlong p L n z.1 (Z z.2.1 * R * Z z.2.2)
  let Y := listGram e (checkedListPower p L (fun z : I × I => W z.1 * R * W z.2) n)
  have hD (i j : H × (I × I)) : (D i j).im = 0 := by
    obtain ⟨a, i, k⟩ := i
    obtain ⟨b, j, l⟩ := j
    by_cases hab : a = b <;> simp [D, hab, Complex.mul_im, hU]
  have h1 : D * Dᴴ = 1 := by
    simp only [D, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, hUr, Matrix.mul_one, Matrix.one_kronecker_one]
  have hV : listGram e V' = Y := by
    have heq := rotate_checked_history p L W R U n
    change rotateList D V = V' at heq
    rw [← heq]
    simp only [listGram, listCoordinate_real_mix_indices e V D hD, Matrix.conjTranspose_mul,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D Dᴴ, h1, Matrix.one_mul]
    exact (checked_pair_gram_history e p L W R n).symm
  have hW (i : I) : (W i).IsHermitian :=
    rotateList_hermitian _ (sqrt_is_real hP.1 hP.2) e he i
  have hZ (i : I) : (Z i).IsHermitian := rotateList_hermitian _ hU W hW i
  have hZsum : (∑ i, Z i * Z i) = covarianceMarginal e P := by
    rw [show Z = rotateList U W from rfl, rotateList_square_sum W U hU hUr]
    exact covarianceColumn_marginal e hP.1 hP.2
  have hVsum : (∑ h, (V' h)ᴴ * V' h) = covarianceMarginal e Y := by
    rw [← hV, listGram_marginal e he hexp]
  change covGram e K Y P = ∑ j, ∑ i, rectSquare (V' j * K * Z i)
  rw [appended_mass_eq_trace V' Z K hK hZ, hVsum, hZsum]
  rfl

/-- Convert the diagonal score inequality to the centered trace score used
in M14. This is a finite-sum identity, not an independent probability bound. -/
theorem centered_entries_eq_trace (w : H → I → ℝ) (U : H → I → Matrix N N ℂ) :
    (∑ z : H × (I × (N × N)),
      (w z.1 z.2.1 - 1 / 2) * Complex.normSq (U z.1 z.2.1 z.2.2.1 z.2.2.2)) =
      ∑ z : H × I, (w z.1 z.2 - 1 / 2) * rectSquare (U z.1 z.2) := by
  simp only [Fintype.sum_prod_type, rectSquare_entries, Finset.mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm

end Papers.LowTotalDegree.Grid
