module

public import Papers.LowTotalDegree.BCSHalting.ComparisonStateVectors
import Mathlib.Tactic

/-! The three-reflection second-moment inequality in the actual state. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.ComparisonOperatorCauchy

open Matrix QuantumParallelRepetition FiniteConditionalProjection
open scoped ComplexOrder MatrixOrder InnerProductSpace

variable {N Ω : Type} [Fintype N] [DecidableEq N] [Fintype Ω]

omit [DecidableEq N] in
theorem expect_add (ρ : DensityMatrix N) (U V : Matrix N N ℂ) :
    expect ρ (U + V) = expect ρ U + expect ρ V := by
  simp only [expect, Matrix.mul_add, Matrix.trace_add, Complex.add_re]

omit [DecidableEq N] in
theorem expect_real_smul (ρ : DensityMatrix N) (r : ℝ) (U : Matrix N N ℂ) :
    expect ρ (r • U) = r * expect ρ U := by
  simp only [expect, Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem expect_one (ρ : DensityMatrix N) : expect ρ 1 = 1 := by
  rw [expect, Matrix.mul_one, ρ.trace_one, Complex.one_re]

omit [DecidableEq N] in
/-- A normalized weighted expectation of a Hermitian observable has square
at most the expected square. The density need not be pure. -/
theorem weighted_state_jensen (ρ : DensityMatrix N) (p : Ω → ℝ)
    (hp : ∀ x, 0 ≤ p x) (h₁ : ∑ x, p x = 1) (R : Ω → Matrix N N ℂ)
    (hR : ∀ x, (R x).IsHermitian) :
    (∑ x, p x * expect ρ (R x)) ^ 2 ≤ ∑ x, p x * expect ρ (R x * R x) := by
  classical
  let U := embed p (fun _ : Ω => stateVector ρ (1 : Matrix N N ℂ))
  let V := embed p (fun x => stateVector ρ (R x))
  have hU : ‖U‖ = 1 := by
    have h : ‖U‖ ^ 2 = 1 := by
      simp only [U, embed_norm_sq p hp, stateVector_norm_sq, Matrix.conjTranspose_one,
        expect_one, mul_one, h₁]
    nlinarith [norm_nonneg U]
  have hUV : ⟪U, V⟫_ℝ = ∑ x, p x * expect ρ (R x) := by
    simp only [U, V, embed_inner p hp, stateVector_inner, Matrix.conjTranspose_one, Matrix.one_mul]
  have hV : ‖V‖ ^ 2 = ∑ x, p x * expect ρ (R x * R x) := by
    have ht (x : Ω) := (hR x).eq
    simp only [V, embed_norm_sq p hp, stateVector_norm_sq, ht]
  have hc := abs_real_inner_le_norm U V
  rw [hU, one_mul, hUV] at hc
  rw [← hV]
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hc 2

/-- This is the exact lower estimate (3u^2-1\le2d), before identifying
the operators with the products from the Alice and Bob measurements. -/
theorem three_reflection_second_moment (ρ : DensityMatrix N) (p : Ω → ℝ)
    (hp : ∀ x, 0 ≤ p x) (h₁ : ∑ x, p x = 1) (V₀ V₁ V₂ : Ω → Matrix N N ℂ)
    (hh₀ : ∀ x, (V₀ x).IsHermitian) (hh₁ : ∀ x, (V₁ x).IsHermitian)
    (hh₂ : ∀ x, (V₂ x).IsHermitian)
    (h₀ : ∀ x, V₀ x * V₀ x = 1) (h₁' : ∀ x, V₁ x * V₁ x = 1)
    (h₂ : ∀ x, V₂ x * V₂ x = 1)
    (u d : ℝ)
    (hu : (∑ x, p x * expect ρ (V₀ x + V₁ x + V₂ x)) = 3 * u)
    (hd : (∑ x, p x * expect ρ
      (symProduct (V₀ x) (V₁ x) + symProduct (V₀ x) (V₂ x) +
        symProduct (V₁ x) (V₂ x))) = 3 * d) :
    3 * u ^ 2 - 1 ≤ 2 * d := by
  have hH (x : Ω) : (V₀ x + V₁ x + V₂ x).IsHermitian :=
    ((hh₀ x).add (hh₁ x)).add (hh₂ x)
  have he := weighted_state_jensen ρ p hp h₁ (fun x => V₀ x + V₁ x + V₂ x) hH
  rw [hu] at he
  simp only [← pow_two, square_sum_three _ _ _ (h₀ _) (h₁' _) (h₂ _),
    expect_add, expect_real_smul, expect_one, mul_one] at he
  have hsum :
      (∑ x, p x * (3 + 2 * (expect ρ (symProduct (V₀ x) (V₁ x)) +
        expect ρ (symProduct (V₀ x) (V₂ x)) + expect ρ (symProduct (V₁ x) (V₂ x))))) =
      3 + 6 * d := by
    let q (x : Ω) := expect ρ (symProduct (V₀ x) (V₁ x)) +
      expect ρ (symProduct (V₀ x) (V₂ x)) + expect ρ (symProduct (V₁ x) (V₂ x))
    have hq : (∑ x, p x * q x) = 3 * d := by simpa only [q, expect_add] using hd
    change (∑ x, p x * (3 + 2 * q x)) = _
    have hr (x : Ω) : p x * (3 + 2 * q x) = 3 * p x + 2 * (p x * q x) := by ring
    rw [show (∑ x, p x * (3 + 2 * q x)) = ∑ x, (3 * p x + 2 * (p x * q x)) from
      Finset.sum_congr rfl (fun x _ => hr x)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h₁, hq]
    ring
  rw [hsum] at he
  nlinarith only [he]

omit [Fintype Ω] in
/-- The symmetrized product of two reflections has fourth-moment observable
between zero and one, even without any commutation relation. -/
theorem symProduct_square_bounds (V W : Matrix N N ℂ)
    (hV : V.IsHermitian) (hW : W.IsHermitian)
    (hV₂ : V * V = 1) (hW₂ : W * W = 1) :
    0 ≤ symProduct V W ^ 2 ∧ symProduct V W ^ 2 ≤ 1 := by
  let R := halfPair V W
  obtain ⟨hR, hl, hu⟩ := halfPair_bounds V W hV hW hV₂ hW₂
  have hs : IsSelfAdjoint R := hR
  have hp : ∀ z ∈ spectrum ℝ R, (-1 : ℝ) ≤ z :=
    (algebraMap_le_iff_le_spectrum hs).mp (by simpa only [map_neg, map_one] using hl)
  have hq : ∀ z ∈ spectrum ℝ R, z ≤ (1 : ℝ) :=
    (le_algebraMap_iff_spectrum_le hs).mp (by simpa only [map_one] using hu)
  let f (z : ℝ) := 2 * z ^ 2 - 1
  have hc : cfc f R = symProduct V W := by
    rw [← quadratic_halfPair V W hV₂ hW₂]
    change cfc f R = quadratic R
    unfold f quadratic
    rw [cfc_sub (fun z : ℝ => 2 * z ^ 2) (fun _ => 1) R (by fun_prop) (by fun_prop),
      cfc_const_mul 2 (fun z : ℝ => z ^ 2) R (by fun_prop), cfc_pow_id R 2 hs,
      cfc_const_one ℝ R hs]
  have hcr : cfc (fun z => f z ^ 2) R = symProduct V W ^ 2 := by
    rw [cfc_pow f 2 R (by dsimp [f]; fun_prop) hs, hc]
  rw [← hcr]
  refine ⟨cfc_nonneg (fun z _ => sq_nonneg (f z)), ?_⟩
  apply (cfc_le_one_iff (fun z => f z ^ 2) R (by dsimp [f]; fun_prop) hs).mpr
  intro z hz
  have hmul := mul_nonneg (sub_nonneg.mpr (hq z hz)) (show 0 ≤ 1 + z by linarith [hp z hz])
  have h₀ : -1 ≤ f z := by dsimp only [f]; nlinarith only [sq_nonneg z]
  have h₁ : f z ≤ 1 := by dsimp only [f]; nlinarith only [hmul]
  nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ 1 + f z by linarith only [h₀])]

end Papers.LowTotalDegree.BCSHalting.ComparisonOperatorCauchy
