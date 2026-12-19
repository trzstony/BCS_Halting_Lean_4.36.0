module

public import Papers.LowTotalDegree.GridSlotSupport
import Mathlib.Tactic

/-! The original one-slot effect budget implies the two exact local
square-root budgets used by the fresh-point filter. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset RevisedTensor
open scoped MatrixOrder ComplexOrder BigOperators

variable {Q A N H T : Type} [Fintype Q] [Fintype A] [Fintype N] [Fintype H] [Fintype T]

/-- The original (uncompressed) effect-to-root replacement pays no
compression leakage. The separate commutator is used only on the second leg. -/
theorem grid_slot_sqrt_costs [Nonempty Q] [Nonempty T] [DecidableEq N]
    (slot : T → Q) (hslot : ∀ u : Q → ℝ, (𝔼 t, u (slot t)) = 𝔼 q, u q)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    (V : T → Matrix H N ℂ) (hV : ∀ t, (V t)ᴴ * V t = 1)
    (E : T → A → Matrix H H ℂ)
    {X : Matrix N N ℂ} (hX : X.IsHermitian) {θ : ℝ}
    (hθ : meanHS (fun t a => localDilationError (V t) (E t a) (M (slot t) a) * X) ≤ θ) :
    let K q a := CFC.sqrt (M q a)
    let e := blockDefect (fun _ : Q => (Fintype.card Q : ℝ)⁻¹) M X
    meanHS (fun t a => (V t * K (slot t) a - E t a * V t) * X) ≤ θ + √e ∧
    meanHS (fun t a => V t * X * K (slot t) a - E t a * V t * X) ≤ θ + √e + √(2 * e) := by
  let p (_ : Q) := (Fintype.card Q : ℝ)⁻¹
  let K q a := CFC.sqrt (M q a)
  let e := blockDefect p M X
  let A₀ t a := localDilationError (V t) (E t a) (M (slot t) a) * X
  let B t a := (M (slot t) a - K (slot t) a) * X
  let C t a := (V t * K (slot t) a - E t a * V t) * X
  let D t a := X * K (slot t) a - K (slot t) a * X
  have hp : ∑ q, p q = 1 := by simp [p, nsmul_eq_mul, Fintype.card_ne_zero]
  have hp0 q : 0 ≤ p q := by positivity
  have hB : meanHS B ≤ √e := by
    have h := (compressed_costs_le_defect p hp0 hp (1 : Matrix N N ℂ)
      (by simp only [Matrix.conjTranspose_one, Matrix.one_mul]) M
      (fun t a => ((hM t).1 a).isHermitian) (fun t a => grid_povm_effect_minus_square (hM t) a) hX)
    simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at h
    have h' := (h (fun t a => (hM t).1 a) (fun t a => grid_povm_cap (hM t) a)
      (fun t => (hM t).2)).2
    change √(𝔼 t, ∑ a, rectSquare ((M (slot t) a - K (slot t) a) * X)) ≤ _
    rw [hslot (fun q => ∑ a, rectSquare ((M q a - K q a) * X)), grid_uniform_expect_sum]
    exact Real.sqrt_le_sqrt h'
  have hD : meanHS D ≤ √(2 * e) := by
    have h := block_sqrt_commutator_budget p hp hp0 M (fun q a => (hM q).1 a)
      (fun q => (hM q).2) hX
    change √(𝔼 t, ∑ a, rectSquare (X * K (slot t) a - K (slot t) a * X)) ≤ _
    rw [hslot (fun q => ∑ a, rectSquare (X * K q a - K q a * X)), grid_uniform_expect_sum]
    refine Real.sqrt_le_sqrt ?_
    have hh (q : Q) (a : A) : rectSquare (X * K q a - K q a * X) =
        hsSquare (K q a * X - X * K q a) := by
      rw [← neg_sub (K q a * X), rectSquare_neg]
      rfl
    simp only [hh]
    exact h
  have hVB (U : T → A → Matrix N N ℂ) : meanHS (fun t a => V t * U t a) = meanHS U := by
    have hh (t : T) (a : A) : rectSquare (V t * U t a) = rectSquare (U t a) := by
      simp only [rectSquare, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (V t)ᴴ (V t), hV t, Matrix.one_mul]
    simp only [meanHS, hh]
  have heq (t : T) (a : A) : A₀ t a + V t * B t a = -C t a := by
    simp only [A₀, B, C, localDilationError, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  have hfirst : meanHS C ≤ θ + √e := by
    have h := meanHS_add A₀ (fun t a => V t * B t a)
    simp only [heq, meanHS, rectSquare_neg] at h
    change meanHS C ≤ meanHS A₀ + meanHS (fun t a => V t * B t a) at h
    rw [hVB] at h
    exact h.trans (add_le_add hθ hB)
  have heq' (t : T) (a : A) : C t a + V t * D t a =
      V t * X * K (slot t) a - E t a * V t * X := by
    simp only [C, D, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  have hlast := meanHS_add C (fun t a => V t * D t a)
  rw [hVB] at hlast
  simp only [heq'] at hlast
  exact ⟨hfirst, hlast.trans (add_le_add hfirst hD)⟩

end Papers.LowTotalDegree.Grid
