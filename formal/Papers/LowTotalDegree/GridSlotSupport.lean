module

public import Papers.LowTotalDegree.GridResidual
public import Papers.LowTotalDegree.GridCompressionError
import Mathlib.Tactic

/-! Restrict the actual ordered-pair dilation to the same support on both
slots. The two laws are uniform separately; no equality of the two answer
maps at repeated points is required. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset RevisedTensor
open scoped BigOperators ComplexOrder MatrixOrder

variable {Q A N H B T : Type} [Fintype Q] [Fintype A] [Fintype N] [Fintype H] [Fintype B]
  [Fintype T]

omit [Fintype Q] [Fintype A] [Fintype N] [Fintype H] [Fintype B] in
/-- Move between uniform ordinary expectation and nonnegative weights. -/
theorem grid_uniform_expect_sum (F : T → ℝ) :
    (𝔼 t, F t) = ∑ t, (Fintype.card T : ℝ)⁻¹ * F t := by
  rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, Finset.mul_sum]

omit [Fintype Q] [Fintype N] [Fintype H] [Fintype B] [Fintype T] in
theorem grid_povm_cap [DecidableEq N] {M : A → Matrix N N ℂ}
    (hM : Comparison.IsPOVM M) (a : A) : (1 - M a).PosSemidef := by
  classical
  have hsum : (∑ b ∈ univ.erase a, M b) + M a = 1 :=
    (sum_erase_add _ _ (mem_univ a)).trans hM.2
  rw [← hsum, add_sub_cancel_right]
  exact posSemidef_sum _ fun b _ => hM.1 b

omit [Fintype Q] [Fintype H] [Fintype B] [Fintype T] in
theorem grid_povm_effect_minus_square [DecidableEq N] {M : A → Matrix N N ℂ}
    (hM : Comparison.IsPOVM M) (a : A) : (M a - M a * M a).PosSemidef := by
  have hc : Commute (M a) (1 - M a) :=
    (Commute.one_right _).sub_right (Commute.refl _)
  have h := (Commute.mul_nonneg (hM.1 a).nonneg (grid_povm_cap hM a).nonneg hc).posSemidef
  simpa only [Matrix.mul_sub, Matrix.mul_one] using h

omit [Fintype Q] [Fintype A] [Fintype N] [Fintype H] [Fintype B] [Fintype T] in
/-- The sum of the slot RMS costs is at most twice the RMS cost of the
hidden uniform slot; the two costs need not agree. -/
theorem grid_hidden_slot_rms {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √a + √b ≤ 2 * √((a + b) / 2) := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith only [Real.sq_sqrt ha, Real.sq_sqrt hb, sq_nonneg (√a - √b)]

/-- An arbitrary uniformly sampled slot inherits the exact local error after
compression. Invoke with `Prod.fst` and `Prod.snd` on the same ordered point
pair, using their own evaluation labels. -/
theorem grid_uniform_slot_support [Nonempty T] [Nonempty Q] [DecidableEq N] [DecidableEq B]
    (slot : T → Q) (hmarg : ∀ f : Q → ℝ, (𝔼 t, f (slot t)) = 𝔼 q, f q)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ q, Comparison.IsPOVM (M q))
    (J : Matrix N B ℂ) (hJ : Jᴴ * J = 1)
    (V : T → Matrix H N ℂ) (hV : ∀ t, (V t)ᴴ * V t = 1)
    (E : T → A → Matrix H H ℂ)
    {X : Matrix N N ℂ} (hX : X.IsHermitian) {Z : Matrix B B ℂ} (hZ : Z.IsHermitian)
    (hcap : (X * X - J * (Z * Z) * Jᴴ).PosSemidef) {θ : ℝ}
    (hθ : meanHS (fun t a => localDilationError (V t) (E t a) (M (slot t) a) * X) ≤ θ) :
    let C := fun q a => Jᴴ * M q a * J
    let d := blockDefect (fun _ : Q => (Fintype.card Q : ℝ)⁻¹) C Z
    meanHS (fun t a => localDilationError (V t * J) (E t a) (CFC.sqrt (C (slot t) a)) * Z)
      ≤ θ + 2 * √d := by
  let C q a := Jᴴ * M q a * J
  let p (_ : Q) := (Fintype.card Q : ℝ)⁻¹
  let d := blockDefect p C Z
  have hC (q : Q) : Comparison.IsPOVM (C q) := by
    refine ⟨fun a => ((hM q).1 a).conjTranspose_mul_mul_same J, ?_⟩
    simp only [C, ← Matrix.sum_mul, ← Matrix.mul_sum, (hM q).2, Matrix.mul_one, hJ]
  have hp : ∑ q, p q = 1 := by
    simp [p, nsmul_eq_mul, Fintype.card_ne_zero]
  have he := compressed_costs_le_defect p (fun _ => by positivity) hp J hJ M
    (fun q a => ((hM q).1 a).isHermitian) (fun q a => grid_povm_effect_minus_square (hM q) a) hZ
    (fun q a => (hC q).1 a) (fun q a => grid_povm_cap (hC q) a) (fun q => (hC q).2)
  have hdom : meanHS (fun t a => localDilationError (V t) (E t a) (M (slot t) a) * J * Z) ≤ θ := by
    apply le_trans _ hθ
    apply Real.sqrt_le_sqrt
    exact expect_le_expect fun t _ => sum_le_sum fun a _ =>
      residual_state_error_le _ J Z X hZ hX hcap
  have h₁ : meanHS (fun t a => (M (slot t) a * J - J * C (slot t) a) * Z) ≤ √d := by
    unfold meanHS
    rw [hmarg (fun q => ∑ a, rectSquare ((M q a * J - J * C q a) * Z)), grid_uniform_expect_sum]
    exact Real.sqrt_le_sqrt he.1
  have h₂ : meanHS (fun t a => (C (slot t) a - CFC.sqrt (C (slot t) a)) * Z) ≤ √d := by
    unfold meanHS
    rw [hmarg (fun q => ∑ a, rectSquare ((C q a - CFC.sqrt (C q a)) * Z)), grid_uniform_expect_sum]
    exact Real.sqrt_le_sqrt he.2
  exact compressed_local_cost J hJ V hV E (fun t => M (slot t)) Z hdom h₁ h₂

end Papers.LowTotalDegree.Grid
