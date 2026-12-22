module

public import Papers.LowTotalDegree.GridAxisError
public import Papers.LowTotalDegree.GridSlotSupport
import Mathlib.Tactic

/-! The conditional axis POVM is the uniform direction average at the
actual point. This proves both one-point budgets used by grid variation. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset RevisedTensor
open scoped BigOperators MatrixOrder ComplexOrder

variable {Q A N H D : Type} [Fintype Q] [Fintype A] [Fintype N] [Fintype H] [Fintype D]

open scoped Classical in
theorem grid_axis_conditional_budget [Nonempty D] [Nonempty Q]
    (V : D × Q → Matrix H N ℂ) (hV : ∀ t, (V t)ᴴ * V t = 1)
    (E : D × Q → A → Matrix H H ℂ)
    (hE : ∀ t a, (E t a).IsHermitian) (hE₂ : ∀ t a, E t a * E t a = E t a)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ q, Comparison.IsPOVM (M q))
    (hAvg : ∀ q a, ∑ i : D, ((Fintype.card D : ℝ)⁻¹ : ℂ) •
      ((V (i, q))ᴴ * E (i, q) a * V (i, q)) = M q a)
    {X : Matrix N N ℂ} (hX : X.IsHermitian) :
    let e := blockDefect (fun _ : Q => (Fintype.card Q : ℝ)⁻¹) M X
    meanHS (fun t a => localDilationError (V t) (E t a) (M t.2 a) * X) ≤ √e ∧
      meanHS (fun t a => localDilationError (V t) (E t a) (CFC.sqrt (M t.2 a)) * X) ≤ √(2 * e) := by
  let p (_ : Q) := (Fintype.card Q : ℝ)⁻¹
  let v := (Fintype.card D : ℝ)⁻¹
  let r (q : Q) (t : D × Q) := if t.2 = q then p q * v else 0
  let R (t : D × Q) (_ : Q) a := E t a
  have hp : ∑ q, p q = 1 := by simp [p, nsmul_eq_mul, Fintype.card_ne_zero]
  have hp₀ (q : Q) : 0 ≤ p q := by positivity
  have hr (q : Q) : ∑ t, r q t = p q := by
    simp only [r, Fintype.sum_prod_type, sum_ite_eq', mem_univ, ite_true, sum_const,
      nsmul_eq_mul, Finset.card_univ, v]
    have hc : (Fintype.card D : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    calc
      _ = p q * ((Fintype.card D : ℝ) * (Fintype.card D : ℝ)⁻¹) := by ring
      _ = p q := by rw [mul_inv_cancel₀ hc, mul_one]
  have havg (q : Q) (a : A) :
      (∑ t, (r q t : ℂ) • ((V t)ᴴ * R t q a * V t)) = (p q : ℂ) • M q a := by
    simp only [Fintype.sum_prod_type, r, R]
    rw [← hAvg q a, Finset.smul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single q]
    · simp only [ite_true, Complex.ofReal_mul, v, smul_smul, Complex.ofReal_inv,
        Complex.ofReal_natCast]
    · intro y _ hy
      simp [hy]
    · simp
  have hθ₁ := effect_dilation_error_le_defect r p hr hp hp₀ V hV R
    (fun t _ => hE t) (fun t _ => hE₂ t) M (fun q a => ((hM q).1 a).isHermitian)
    (fun q => (hM q).2) havg hX
  have hθ₂ := dilation_error_budget r p hr hp hp₀ V hV R
    (fun t _ => hE t) (fun t _ => hE₂ t) M (fun q a => (hM q).1 a)
    (fun q => (hM q).2) havg hX
  have hm (F : D × Q → Q → ℝ) :
      (∑ q, ∑ t, r q t * F t q) = 𝔼 t, F t t.2 := by
    rw [sum_comm, grid_uniform_expect_sum]
    refine sum_congr rfl fun t _ => ?_
    simp only [r, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, Fintype.card_prod,
      Nat.cast_mul, _root_.mul_inv_rev, p, v]
  dsimp only [meanHS]
  rw [hm] at hθ₁ hθ₂
  exact ⟨Real.sqrt_le_sqrt hθ₁, Real.sqrt_le_sqrt hθ₂⟩

end Papers.LowTotalDegree.Grid
