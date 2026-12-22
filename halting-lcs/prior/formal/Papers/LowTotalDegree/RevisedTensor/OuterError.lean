module

public import Papers.LowTotalDegree.RevisedTensor.CheckTelescope
public import Papers.LowTotalDegree.RevisedTensor.CentralReplacement
import Mathlib.Tactic

/-! Passing from a Hilbert–Schmidt distance to an error in the outer fraction. -/

@[expose] public section
namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset
open scoped ComplexOrder MatrixOrder

variable {I N : Type*} [Fintype I] [Fintype N]

theorem rectSquare_list_triangle (U V : I → Matrix N N ℂ) :
    √(∑ i, rectSquare (U i + V i)) ≤
      √(∑ i, rectSquare (U i)) + √(∑ i, rectSquare (V i)) := by
  simpa only [Fintype.sum_unique, one_mul] using
    rectSquare_weighted_triangle (fun _ : Unit => (1 : ℝ)) (fun _ => zero_le_one)
      (fun _ i => U i) (fun _ i => V i)

theorem rectSquare_weighted_score_change (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∀ i, w i ≤ 1) (U V : I → Matrix N N ℂ)
    (hU : ∑ i, rectSquare (U i) ≤ 1) (hV : ∑ i, rectSquare (V i) ≤ 1) :
    (∑ i, w i * rectSquare (U i)) ≤
      (∑ i, w i * rectSquare (V i)) + 2 * √(∑ i, rectSquare (U i - V i)) := by
  let a := ∑ i, w i * rectSquare (U i)
  let b := ∑ i, w i * rectSquare (V i)
  let e := √(∑ i, rectSquare (U i - V i))
  have hnon (F : I → Matrix N N ℂ) : 0 ≤ ∑ i, w i * rectSquare (F i) :=
    sum_nonneg fun i _ => mul_nonneg (hw i) (hsSquare_nonneg _)
  have hle (F : I → Matrix N N ℂ) :
      (∑ i, w i * rectSquare (F i)) ≤ ∑ i, rectSquare (F i) :=
    sum_le_sum fun i _ => mul_le_of_le_one_left (hsSquare_nonneg _) (hw1 i)
  have ht := rectSquare_weighted_triangle w hw
    (fun i (_ : Unit) => V i) (fun i (_ : Unit) => U i - V i)
  have heq (i : I) : V i + (U i - V i) = U i := by abel
  simp only [Fintype.sum_unique, heq] at ht
  have hdiff : √a - √b ≤ e := by
    have hh := ht.trans (add_le_add le_rfl (Real.sqrt_le_sqrt (hle fun i => U i - V i)))
    change √a ≤ √b + e at hh
    linarith
  have ha : √a ≤ 1 := by simpa using Real.sqrt_le_sqrt ((hle U).trans hU)
  have hb : √b ≤ 1 := by simpa using Real.sqrt_le_sqrt ((hle V).trans hV)
  have hsum : √a + √b ≤ 2 := by linarith
  have hsum0 : 0 ≤ √a + √b := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have he : 0 ≤ e := Real.sqrt_nonneg _
  have hh := mul_le_mul_of_nonneg_right hdiff hsum0
  have h2 := mul_le_mul_of_nonneg_left hsum he
  have hsa := Real.sq_sqrt (hnon U)
  have hsb := Real.sq_sqrt (hnon V)
  change a ≤ b + 2 * e
  nlinarith only [hh, h2, hsa, hsb]

theorem state_append_cap [DecidableEq N] (W : I → Matrix N N ℂ)
    (hW : ∀ i, (W i).IsHermitian) {X : Matrix N N ℂ} (hX : X.PosDef)
    (hA : (X * X - ∑ i, W i * W i).PosSemidef) :
    (1 - ∑ i, (X⁻¹ * W i) * (X⁻¹ * W i)ᴴ).PosSemidef := by
  have h := hA.conjTranspose_mul_mul_same X⁻¹
  have hdet := (Matrix.isUnit_iff_isUnit_det X).mp hX.isUnit
  have hInv : X⁻¹ * (X * X) * X⁻¹ = 1 := by
    rw [← Matrix.mul_assoc X⁻¹ X X, Matrix.nonsing_inv_mul _ hdet, one_mul,
      Matrix.mul_nonsing_inv _ hdet]
  rw [hX.posSemidef.inv.isHermitian.eq, Matrix.mul_sub, Matrix.sub_mul, hInv,
    Matrix.mul_sum, Matrix.sum_mul] at h
  convert h using 1
  simp only [Matrix.conjTranspose_mul, (hW _).eq,
    hX.posSemidef.inv.isHermitian.eq, Matrix.mul_assoc]

theorem state_pair_triple_mass [DecidableEq N] (W : I → Matrix N N ℂ)
    (hW : ∀ i, (W i).IsHermitian) {X : Matrix N N ℂ} (hX : X.PosDef)
    (ht : (X * X).trace.re = 1)
    (hA : (X * X - ∑ i, W i * W i).PosSemidef) :
    2 * (∑ i, W i * W i).trace.re - 1 ≤ ∑ i, ∑ j, hsSquare (pairProduct W X⁻¹ i j) ∧
      (∑ i, ∑ j, ∑ k, hsSquare (tripleProduct W X⁻¹ i j k)) ≤ 1 := by
  let A := ∑ i, W i * W i
  have hcap := state_append_cap W hW hX hA
  have hmass := state_mixed_trace_lower hX ht hA hA
  have he := challengerPair_mass_exact W hX.posSemidef.inv.isHermitian hW
  change (∑ i, ∑ j, hsSquare (pairProduct W X⁻¹ i j)) = (A * (X⁻¹ * A * X⁻¹)).trace.re at he
  constructor
  · rw [he, Matrix.trace_mul_comm A]
    change A.trace.re + A.trace.re - 1 ≤ (X⁻¹ * A * X⁻¹ * A).trace.re at hmass
    change 2 * A.trace.re - 1 ≤ _
    linarith only [hmass]
  · have htr := (Complex.nonneg_iff.mp hA.trace_nonneg).1
    simp only [Matrix.trace_sub, Complex.sub_re, ht, sub_nonneg] at htr
    calc
      _ ≤ ∑ i, ∑ j, hsSquare (pairProduct W X⁻¹ i j) := by
        refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
        simpa only [tripleProduct, Matrix.mul_assoc] using
          hs_append_le (fun k => X⁻¹ * W k) (pairProduct W X⁻¹ i j) hcap
      _ ≤ ∑ i, hsSquare (W i) := by
        refine sum_le_sum fun i _ => ?_
        simpa only [pairProduct, Matrix.mul_assoc] using
          hs_append_le (fun j => X⁻¹ * W j) (W i) hcap
      _ ≤ 1 := by simpa only [hsSquare, (hW _).eq, ← Complex.re_sum, ← Matrix.trace_sum] using htr

theorem append_list_mass [DecidableEq N] {J : Type*} [Fintype J]
    (L : I → Matrix N N ℂ) (hL : (1 - ∑ i, L i * (L i)ᴴ).PosSemidef)
    (B : J → Matrix N N ℂ) :
    (∑ j : J × I, rectSquare (B j.1 * L j.2)) ≤ ∑ j, rectSquare (B j) := by
  simp only [Fintype.sum_prod_type]
  exact sum_le_sum fun j _ => hs_append_le L (B j) hL

theorem append_list_distance [DecidableEq N] {J : Type*} [Fintype J]
    (L : I → Matrix N N ℂ) (hL : (1 - ∑ i, L i * (L i)ᴴ).PosSemidef)
    (U V : J → Matrix N N ℂ) :
    √(∑ j : J × I, rectSquare (U j.1 * L j.2 - V j.1 * L j.2)) ≤
      √(∑ j, rectSquare (U j - V j)) := by
  simp only [← Matrix.sub_mul]
  exact Real.sqrt_le_sqrt (append_list_mass L hL fun j => U j - V j)

theorem checkedPair_distance_total {Q A : Type*} [Fintype Q] [Fintype A] [DecidableEq N]
    (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (K : Q → A → Matrix N N ℂ) (hK : ∀ x, ∑ a, (K x a)ᴴ * K x a = 1)
    (L : Q → A → Matrix N N ℂ) (W V : I → Matrix N N ℂ) (n : ℕ) {b c : ℝ}
    (hb : √(∑ j : CheckPath Q A Unit n × I,
      rectSquare (checkAlong p L n j.1 (W j.2) - leftAlong p K n j.1 (W j.2))) ≤ b)
    (hc : √(∑ i, rectSquare (W i - V i)) ≤ c) :
    √(∑ j : CheckPath Q A Unit n × I,
      rectSquare (checkAlong p L n j.1 (W j.2) - leftAlong p K n j.1 (V j.2))) ≤ b + c := by
  let U (j : CheckPath Q A Unit n × I) :=
    checkAlong p L n j.1 (W j.2) - leftAlong p K n j.1 (W j.2)
  let E (j : CheckPath Q A Unit n × I) := leftAlong p K n j.1 (W j.2 - V j.2)
  have he (j) : U j + E j =
      checkAlong p L n j.1 (W j.2) - leftAlong p K n j.1 (V j.2) := by
    simp only [U, E, leftAlong_sub]
    abel
  have ht := rectSquare_list_triangle U E
  simp only [he] at ht
  apply ht.trans (add_le_add hb ?_)
  change √(∑ j : CheckPath Q A Unit n × I,
    rectSquare (leftAlong p K n j.1 (W j.2 - V j.2))) ≤ c
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [leftAlong_isometry p hp hp1 K hK]
  exact hc

omit [Fintype I] [Fintype N] in
theorem outer_removal_constant :
    √(1 / 100000 : ℝ) + (1 / 100000 : ℝ) +
      90 * (2 * (1 / 100000 : ℝ) + 4 * (1 / 100000 : ℝ) ^ 2) < 5 / 1000 := by
  have h : √(1 / 100000 : ℝ) ≤ 317 / 100000 := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 317 / 100000 by norm_num)]
    apply Real.sqrt_le_sqrt
    norm_num
  linarith

theorem rotateList_square_sum [DecidableEq I] (W : I → Matrix N N ℂ)
    (U : Matrix I I ℂ) (hU : ∀ i j, (U i j).im = 0) (hu : U * Uᴴ = 1) :
    (∑ i, rotateList U W i * rotateList U W i) = ∑ i, W i * W i := by
  have htrans : Uᵀ = Uᴴ := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.conjTranspose_apply]
    apply Complex.ext <;> simp [hU]
  rw [rotateList_marginal, htrans, hu]
  simp [covarianceMarginal, Matrix.one_apply]

theorem rotateList_gram_of_unitary [DecidableEq I] (e W : I → Matrix N N ℂ)
    (U : Matrix I I ℂ) (hU : ∀ i j, (U i j).im = 0) (hu : U * Uᴴ = 1) :
    listGram e (rotateList U W) = listGram e W := by
  simp only [listGram, listCoordinate_real_mix e W U hU, Matrix.conjTranspose_mul,
    Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U Uᴴ, hu, Matrix.one_mul]

set_option maxHeartbeats 650000 in
-- The left-history lift acts on the output of a reindexed appended pair list.
theorem weighted_history_score_transport {Q A J : Type*}
    [Fintype Q] [Fintype A] [Fintype J] [DecidableEq N]
    (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (K : Q → A → Matrix N N ℂ) (hK : ∀ x, ∑ a, (K x a)ᴴ * K x a = 1)
    (L : I → Matrix N N ℂ) (hL : (1 - ∑ i, L i * (L i)ᴴ).PosSemidef) (n : ℕ)
    (w : J × I → ℝ) (hw : ∀ j, 0 ≤ w j) (hw1 : ∀ j, w j ≤ 1)
    (U : CheckPath Q A Unit n × J → Matrix N N ℂ) (V : J → Matrix N N ℂ)
    (hU : ∑ j, rectSquare (U j) ≤ 1) (hV : ∑ j, rectSquare (V j) ≤ 1)
    {c : ℝ}
    (hc : √(∑ j : CheckPath Q A Unit n × J,
      rectSquare (U j - leftAlong p K n j.1 (V j.2))) ≤ c) :
    (∑ j : (CheckPath Q A Unit n × J) × I, w (j.1.2, j.2) * rectSquare (U j.1 * L j.2)) ≤
      (∑ j : J × I, w j * rectSquare (V j.1 * L j.2)) + 2 * c := by
  let V' (j : CheckPath Q A Unit n × J) := leftAlong p K n j.1 (V j.2)
  have hV' : (∑ j, rectSquare (V' j)) ≤ 1 := by
    simp only [V', Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simpa only [leftAlong_isometry p hp hp1 K hK] using hV
  have h := rectSquare_weighted_score_change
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
    (mul_le_mul_of_nonneg_left ((append_list_distance L hL U V').trans hc) (by norm_num)))

theorem checkAlong_mass_of_marginal {Q A : Type*} [Fintype Q] [Fintype A]
    (p : Q → ℝ) (L : Q → A → Matrix N N ℂ)
    (W : I → Matrix N N ℂ) {ρ : Matrix N N ℂ} (hρ : ρ.trace.re = 1) (n : ℕ)
    (hr : (ρ - ∑ j, (checkedListPower p L W n j)ᴴ * checkedListPower p L W n j).PosSemidef) :
    (∑ j : CheckPath Q A Unit n × I, rectSquare (checkAlong p L n j.1 (W j.2))) ≤ 1 := by
  have he : (∑ j : CheckPath Q A I n, rectSquare (checkedListPower p L W n j)) =
      ∑ j : CheckPath Q A Unit n × I, rectSquare (checkAlong p L n j.1 (W j.2)) :=
    Fintype.sum_equiv (checkPathEquiv n) _ _ fun j => by rw [checkedListPower_history]; rfl
  rw [← he]
  have hh := (Complex.nonneg_iff.mp hr.trace_nonneg).1
  simpa only [Matrix.trace_sub, Complex.sub_re, hρ, Matrix.trace_sum, Complex.re_sum,
    sub_nonneg, rectSquare] using hh

end Papers.LowTotalDegree.RevisedTensor
