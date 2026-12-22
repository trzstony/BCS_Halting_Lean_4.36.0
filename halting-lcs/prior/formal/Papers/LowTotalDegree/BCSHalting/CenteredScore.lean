module

public import Papers.LowTotalDegree.RevisedTensor.OuterError
import Mathlib.Tactic

/-! Centering the outer matrix fraction divides its Lipschitz constant by two.
This is needed for the numerical constants of the new four-copy contradiction. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting

open Matrix Finset RevisedTensor
open scoped ComplexOrder MatrixOrder

variable {N I : Type*} [Fintype N] [Fintype I]

omit [Fintype I] in
private theorem rectSquare_real_smul (c : ℝ) (Z : Matrix N N ℂ) :
    rectSquare ((c : ℂ) • Z) = c ^ 2 * rectSquare Z := by
  simp only [rectSquare, check_smul_adjoint, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← Complex.ofReal_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, pow_two]

omit [Fintype I] in
private theorem score_difference_inner (c : ℝ) (U V : Matrix N N ℂ) :
    ((U - V)ᴴ * ((c : ℂ) • (U + V))).trace.re =
      c * rectSquare U - c * rectSquare V := by
  have h : (Vᴴ * U).trace.re = (Uᴴ * V).trace.re := by
    have he : Vᴴ * U = (Uᴴ * V)ᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [he, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
  simp only [Matrix.conjTranspose_sub, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Matrix.sub_mul,
    Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add, Complex.sub_re, Complex.add_re, h,
    rectSquare]
  ring

theorem centered_score_change (w : I → ℝ) (hw : ∀ i, -(1 / 2 : ℝ) ≤ w i)
    (hw1 : ∀ i, w i ≤ (1 / 2 : ℝ)) (U V : I → Matrix N N ℂ)
    (hU : ∑ i, rectSquare (U i) ≤ 1) (hV : ∑ i, rectSquare (V i) ≤ 1) :
    (∑ i, w i * rectSquare (U i)) ≤
      (∑ i, w i * rectSquare (V i)) + √(∑ i, rectSquare (U i - V i)) := by
  let Y (i : I) := (w i : ℂ) • (U i + V i)
  have hcs := weighted_trace_cauchy (fun _ : Unit => (1 : ℝ)) (fun _ => zero_le_one)
    (fun _ i => U i - V i) (fun _ i => Y i)
  simp only [Fintype.sum_unique, one_mul, Y, score_difference_inner, sum_sub_distrib] at hcs
  have htri := rectSquare_list_triangle U V
  have htri' : √(∑ i, rectSquare (U i + V i)) ≤ 2 := htri.trans (by
    have hu := (Real.sqrt_le_sqrt hU).trans_eq Real.sqrt_one
    have hv := (Real.sqrt_le_sqrt hV).trans_eq Real.sqrt_one
    linarith only [hu, hv])
  have hB : (∑ i, rectSquare (Y i)) ≤ 1 := by
    calc
      _ ≤ ∑ i, (1 / 4 : ℝ) * rectSquare (U i + V i) := by
        refine sum_le_sum fun i _ => ?_
        rw [rectSquare_real_smul]
        refine mul_le_mul_of_nonneg_right ?_ (hsSquare_nonneg _)
        have hn := mul_nonneg (sub_nonneg.mpr (hw1 i)) (show 0 ≤ w i + 1 / 2 by
          linarith only [hw i])
        nlinarith only [hn]
      _ ≤ 1 := by
        rw [← Finset.mul_sum]
        have h := (Real.sqrt_le_iff.mp htri').2
        linarith only [h]
  have hB' := (Real.sqrt_le_sqrt hB).trans_eq Real.sqrt_one
  have ha := mul_le_mul_of_nonneg_left hB' (Real.sqrt_nonneg (∑ i, rectSquare (U i - V i)))
  change _ ≤ √(∑ i, rectSquare (U i - V i)) * √(∑ i, rectSquare (Y i)) at hcs
  linarith only [hcs, ha]

set_option maxHeartbeats 650000 in
-- The left-history lift acts on the output of a reindexed appended pair list.
theorem centered_history_score_transport {Q A J : Type*}
    [Fintype Q] [Fintype A] [Fintype J] [DecidableEq N]
    (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (K : Q → A → Matrix N N ℂ) (hK : ∀ x, ∑ a, (K x a)ᴴ * K x a = 1)
    (L : I → Matrix N N ℂ) (hL : (1 - ∑ i, L i * (L i)ᴴ).PosSemidef) (n : ℕ)
    (w : J × I → ℝ) (hw : ∀ j, -(1 / 2 : ℝ) ≤ w j) (hw1 : ∀ j, w j ≤ (1 / 2 : ℝ))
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
    (fun j => hw _) (fun j => hw1 _) (fun j => U j.1 * L j.2) (fun j => V' j.1 * L j.2)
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
  exact h.trans (add_le_add le_rfl
    ((append_list_distance L hL U V').trans hc))


end Papers.LowTotalDegree.BCSHalting
