module

public import Papers.LowTotalDegree.RevisedTensor.OuterError
import Mathlib.Tactic

/-! Centering the outer fraction at 1/2 gives the precise Lipschitz bound
needed at s=2⁻¹² and 160 checks. The weights are signed. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset RevisedTensor
open scoped MatrixOrder ComplexOrder BigOperators

variable {I N : Type*} [Fintype I] [Fintype N]

omit [Fintype I] in
private theorem rectSquare_smul_signed (w : ℝ) (U : Matrix N N ℂ) :
    rectSquare ((w : ℂ) • U) = w ^ 2 * rectSquare U := by
  simp only [rectSquare_entries, Matrix.smul_apply, smul_eq_mul, Complex.normSq_mul,
    Complex.normSq_ofReal, Finset.mul_sum, pow_two]

/-- For centered coefficient weights of modulus at most 1/2 the weighted
quadratic form is one-Lipschitz on the Hilbert–Schmidt unit ball. -/
theorem centered_score_change (w : I → ℝ) (hw : ∀ i, |w i| ≤ 1 / 2)
    (U V : I → Matrix N N ℂ)
    (hU : ∑ i, rectSquare (U i) ≤ 1) (hV : ∑ i, rectSquare (V i) ≤ 1) :
    (∑ i, w i * rectSquare (U i)) ≤
      (∑ i, w i * rectSquare (V i)) + √(∑ i, rectSquare (U i - V i)) := by
  classical
  let E (i : I) := U i - V i
  let U' (i : I) := (w i : ℂ) • U i
  let V' (i : I) := (w i : ℂ) • V i
  have hweights (F : I → Matrix N N ℂ) (hF : ∑ i, rectSquare (F i) ≤ 1) :
      √(∑ i, rectSquare ((w i : ℂ) • F i)) ≤ 1 / 2 := by
    apply (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 1 / 2)).2
    simp only [rectSquare_smul_signed]
    have h : (∑ i, (w i) ^ 2 * rectSquare (F i)) ≤
        ∑ i, (1 / 2 : ℝ) ^ 2 * rectSquare (F i) := by
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (hsSquare_nonneg _)
      nlinarith only [sq_abs (w i), hw i, abs_nonneg (w i),
        mul_nonneg (sub_nonneg.mpr (hw i)) (add_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (abs_nonneg (w i)))]
    rw [← mul_sum] at h
    nlinarith only [h, hF]
  have hU' : √(∑ i, rectSquare (U' i)) ≤ 1 / 2 := hweights U hU
  have hV' : √(∑ i, rectSquare (V' i)) ≤ 1 / 2 := hweights V hV
  have hu := weighted_trace_cauchy (fun _ : I => (1 : ℝ)) (fun _ => zero_le_one)
    (fun i (_ : Unit) => E i) (fun i (_ : Unit) => U' i)
  have hv := weighted_trace_cauchy (fun _ : I => (1 : ℝ)) (fun _ => zero_le_one)
    (fun i (_ : Unit) => V' i) (fun i (_ : Unit) => E i)
  simp only [Fintype.sum_unique, one_mul] at hu hv
  have he : ∀ i, w i * rectSquare (U i) - w i * rectSquare (V i) =
      ((E i)ᴴ * U' i).trace.re + ((V' i)ᴴ * E i).trace.re := by
    intro i
    have h := trace_covariance_change (1 : Matrix N N ℂ) (U i) (V i) Matrix.isHermitian_one
    simp only [Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, ← rectSquare_trace_output] at h
    simp only [U', V', E, check_smul_adjoint, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    linarith only [congrArg (fun t : ℝ => w i * t) h]
  have h := sum_congr (rfl : (univ : Finset I) = univ) (fun i _ => he i)
  rw [sum_sub_distrib, sum_add_distrib] at h
  have he₀ : 0 ≤ √(∑ i, rectSquare (E i)) := Real.sqrt_nonneg _
  have h1 := hu.trans (mul_le_mul_of_nonneg_left hU' he₀)
  have h2 := hv.trans (mul_le_mul_of_nonneg_right hV' he₀)
  change _ ≤ _ + √(∑ i, rectSquare (E i))
  linarith only [h, h1, h2]

set_option maxHeartbeats 650000 in
-- Reindex the appended pair and preserve the signed weight through left-history isometry.
/-- Signed marked-slot score transport, with unit rather than factor-two
Lipschitz cost. -/
theorem centered_history_score_transport {Q A J : Type*}
    [Fintype Q] [Fintype A] [Fintype J] [DecidableEq N]
    (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (K : Q → A → Matrix N N ℂ) (hK : ∀ x, ∑ a, (K x a)ᴴ * K x a = 1)
    (L : I → Matrix N N ℂ) (hL : (1 - ∑ i, L i * (L i)ᴴ).PosSemidef) (n : ℕ)
    (w : J × I → ℝ) (hw : ∀ j, |w j| ≤ 1 / 2)
    (U : CheckPath Q A Unit n × J → Matrix N N ℂ) (V : J → Matrix N N ℂ)
    (hU : ∑ j, rectSquare (U j) ≤ 1) (hV : ∑ j, rectSquare (V j) ≤ 1)
    {c : ℝ}
    (hc : √(∑ j : CheckPath Q A Unit n × J,
      rectSquare (U j - leftAlong p K n j.1 (V j.2))) ≤ c) :
    (∑ j : (CheckPath Q A Unit n × J) × I, w (j.1.2, j.2) * rectSquare (U j.1 * L j.2)) ≤
      (∑ j : J × I, w j * rectSquare (V j.1 * L j.2)) + c := by
  let V' (j : CheckPath Q A Unit n × J) := leftAlong p K n j.1 (V j.2)
  have hV' : (∑ j, rectSquare (V' j)) ≤ 1 := by
    simp only [V', Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simpa only [leftAlong_isometry p hp hp1 K hK] using hV
  have h := centered_score_change
    (fun j : (CheckPath Q A Unit n × J) × I => w (j.1.2, j.2))
    (fun _ => hw _) (fun j => U j.1 * L j.2) (fun j => V' j.1 * L j.2)
    ((append_list_mass L hL U).trans hU) ((append_list_mass L hL V').trans hV')
  have hcollapse : (∑ j : (CheckPath Q A Unit n × J) × I,
      w (j.1.2, j.2) * rectSquare (V' j.1 * L j.2)) =
      ∑ j : J × I, w j * rectSquare (V j.1 * L j.2) := by
    calc
      _ = ∑ j : CheckPath Q A Unit n × (J × I),
          w j.2 * rectSquare (leftAlong p K n j.1 (V j.2.1 * L j.2.2)) := by
        refine Fintype.sum_equiv (Equiv.prodAssoc _ _ _) _ _ ?_
        rintro ⟨⟨history, j⟩, i⟩
        rw [leftAlong_mul]
        rfl
      _ = _ := by
        simp only [Fintype.sum_prod_type (α₁ := CheckPath Q A Unit n)]
        exact leftAlong_weighted_isometry p hp hp1 K hK w (fun j => V j.1 * L j.2) n
  rw [hcollapse] at h
  exact h.trans (add_le_add le_rfl ((append_list_distance L hL U V').trans hc))

end Papers.LowTotalDegree.Grid
