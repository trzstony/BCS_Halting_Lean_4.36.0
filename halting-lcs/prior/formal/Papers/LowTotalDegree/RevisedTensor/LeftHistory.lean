module

public import Papers.LowTotalDegree.RevisedTensor.OuterVector
public import Papers.LowTotalDegree.RevisedTensor.OneSidedCheck
import Mathlib.Tactic

/-! The one-sided sampled histories leave input labels fixed and act isometrically on
the output (M14). -/

@[expose] public section
namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset
open scoped ComplexOrder MatrixOrder

variable {Q A N : Type*} [Fintype N]

/-- Apply the one-sided operation along the same history as the actual check. -/
noncomputable def leftAlong (p : Q → ℝ) (K : Q → A → Matrix N N ℂ) :
    (n : ℕ) → CheckPath Q A Unit n → Matrix N N ℂ → Matrix N N ℂ
  | 0 => fun _ W => W
  | n + 1 => fun h W => (√(p h.1) : ℂ) • (K h.1 h.2.1 * leftAlong p K n h.2.2 W)

theorem leftAlong_mul (p : Q → ℝ) (K : Q → A → Matrix N N ℂ)
    (n : ℕ) (h : CheckPath Q A Unit n) (W B : Matrix N N ℂ) :
    leftAlong p K n h (W * B) = leftAlong p K n h W * B := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [leftAlong, ih, Matrix.mul_assoc, Matrix.smul_mul]

theorem leftAlong_sub (p : Q → ℝ) (K : Q → A → Matrix N N ℂ)
    (n : ℕ) (h : CheckPath Q A Unit n) (W B : Matrix N N ℂ) :
    leftAlong p K n h (W - B) = leftAlong p K n h W - leftAlong p K n h B := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [leftAlong, ih, Matrix.mul_sub, smul_sub]

variable [Fintype Q] [Fintype A] [DecidableEq N]

theorem left_step_isometry (p : Q → ℝ) (hp1 : ∑ x, p x = 1)
    (K : Q → A → Matrix N N ℂ) (hK : ∀ x, ∑ a, (K x a)ᴴ * K x a = 1) (V : Matrix N N ℂ) :
    (∑ x, p x * ∑ a, rectSquare (K x a * V)) = rectSquare V := by
  have h (x : Q) : (∑ a, rectSquare (K x a * V)) = rectSquare V := by
    simp only [rectSquare, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Complex.re_sum,
      ← Matrix.trace_sum, ← Matrix.mul_sum]
    simp only [← Matrix.mul_assoc (K x _ )ᴴ, ← Matrix.sum_mul, hK, Matrix.one_mul]
  simp only [h, ← Finset.sum_mul, hp1, one_mul]

theorem leftAlong_isometry (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (K : Q → A → Matrix N N ℂ) (hK : ∀ x, ∑ a, (K x a)ᴴ * K x a = 1)
    (V : Matrix N N ℂ) (n : ℕ) :
    (∑ h : CheckPath Q A Unit n, rectSquare (leftAlong p K n h V)) = rectSquare V := by
  induction n with
  | zero =>
    calc
      _ = ∑ _ : Unit, rectSquare V := Fintype.sum_equiv Equiv.ulift _ _ fun _ => rfl
      _ = _ := Fintype.sum_unique _
  | succ n ih =>
    change (∑ h : Q × (A × CheckPath Q A Unit n),
      rectSquare ((√(p h.1) : ℂ) • (K h.1 h.2.1 * leftAlong p K n h.2.2 V))) = _
    simp only [Fintype.sum_prod_type, check_smul_mass _ (hp _)]
    simp only [← Finset.mul_sum]
    conv_lhs =>
      enter [2, x]
      rw [sum_comm]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, left_step_isometry p hp1 K hK, ih]

/-- An arbitrary weight on the input labels commutes with the output isometry. -/
theorem leftAlong_weighted_isometry {J : Type*} [Fintype J]
    (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (K : Q → A → Matrix N N ℂ) (hK : ∀ x, ∑ a, (K x a)ᴴ * K x a = 1)
    (w : J → ℝ) (V : J → Matrix N N ℂ) (n : ℕ) :
    (∑ h : CheckPath Q A Unit n, ∑ j, w j * rectSquare (leftAlong p K n h (V j))) =
      ∑ j, w j * rectSquare (V j) := by
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, leftAlong_isometry p hp hp1 K hK]

end Papers.LowTotalDegree.RevisedTensor
