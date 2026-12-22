module

public import Papers.LowTotalDegree.GridChallengers
public import Papers.LowTotalDegree.GridCenteredScore
import Mathlib.Tactic

/-! Remove the actual 160 state checks using the sum of the prefix defects,
and retain the centered M14 constant. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset RevisedTensor
open scoped MatrixOrder ComplexOrder BigOperators

set_option maxRecDepth 4096

variable {N I Q A : Type} [Fintype N] [Fintype I] [Fintype Q] [Fintype A]

omit [Fintype N] [Fintype I] [Fintype Q] [Fintype A] in
/-- Cauchy–Schwarz on all prefix costs, not a worst-case bound per step. -/
theorem grid_prefix_sqrt_sum (d : ℕ → ℝ) (hd : ∀ j, 0 ≤ d j)
    (h : ∑ j ∈ range 160, d j ≤ 13 * (1 / 4096 : ℝ) ^ 2) :
    ∑ j ∈ range 160, √(d j) ≤ √(13 * 160 : ℝ) * (1 / 4096 : ℝ) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (range 160) (fun j => √(d j)) (fun _ => (1 : ℝ))
  simp only [mul_one, Real.sq_sqrt (hd _), one_pow, sum_const, card_range, nsmul_eq_mul] at hcs
  have hs : (∑ j ∈ range 160, √(d j)) ^ 2 ≤ (√(13 * 160 : ℝ) * (1 / 4096 : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13 * 160)]
    have hn : (∑ x ∈ range 160, √(d x)) ^ 2 ≤
        (∑ x ∈ range 160, d x) * (160 : ℝ) := by exact_mod_cast hcs
    linarith only [hn, mul_le_mul_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 160)]
  exact (sq_le_sq₀ (by positivity) (by positivity)).1 hs

private theorem grid_check_history_split
    (p : Q → ℝ) (L K : Q → A → Matrix N N ℂ) (W : I → Matrix N N ℂ) (n : ℕ) :
    (∑ j : CheckPath Q A I n,
      rectSquare (checkedListPower p L W n j - leftCheckedPath p K W n j)) =
    ∑ j : CheckPath Q A Unit n × I,
      rectSquare (checkAlong p L n j.1 (W j.2) - leftAlong p K n j.1 (W j.2)) := by
  exact Fintype.sum_equiv (checkPathEquiv n) _ _ fun j => by
    rw [checkedListPower_history]
    rfl

/-- Exact RMS cost for removing the checks from an actual challenger list. -/
theorem grid_checkedPath_160_telescope [DecidableEq N]
    (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    (W : I → Matrix N N ℂ) {X : Matrix N N ℂ} (hX : X.PosDef)
    (ht : (X * X).trace.re = 1)
    (hl : (X * X - ∑ i, W i * (W i)ᴴ).PosSemidef)
    (hr : (X * X - ∑ i, (W i)ᴴ * W i).PosSemidef)
    (hδ : blockDefect p M X ≤ (1 / 4096 : ℝ) ^ 8)
    (hM3 : GridM3Budget p M X)
    (hd : (∑ i, blockDefect p M (W i)) ≤ 3 * (1 / 4096 : ℝ) ^ 2) :
    let K (x : Q) (a : A) := CFC.sqrt (M x a)
    let L (x : Q) := stateCheckFactor (K x) X
    √(∑ j : CheckPath Q A Unit 160 × I,
      rectSquare (checkAlong p L 160 j.1 (W j.2) - leftAlong p K 160 j.1 (W j.2))) ≤
      √(13 * 160 : ℝ) * (1 / 4096 : ℝ) + 4 * 160 * (1 / 4096 : ℝ) ^ 2 := by
  generalize hn : (160 : ℕ) = n
  let K (x : Q) (a : A) := CFC.sqrt (M x a)
  let L (x : Q) := stateCheckFactor (K x) X
  let d (k : ℕ) := ∑ i, blockDefect p M (checkedListPower p L W k i)
  let c (k : ℕ) := √(d k) + 4 * (1 / 4096 : ℝ) ^ 2
  have hK (x : Q) (a : A) : (K x a).IsHermitian :=
    (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have hsq (x : Q) (a : A) : K x a * K x a = M x a :=
    CFC.sqrt_mul_sqrt_self _ ((hM x).1 a).nonneg
  have hK1 (x : Q) : ∑ a, K x a * K x a = 1 := by simpa only [hsq] using (hM x).2
  have hK2 (x : Q) : ∑ a, (K x a)ᴴ * K x a = 1 := by
    simpa only [(hK x _).eq] using hK1 x
  have hloc (k : ℕ) :
      let V := checkedListPower p L W k
      √(∑ x, p x * ∑ a, ∑ i, rectSquare (L x a * V i * (L x a)ᴴ - K x a * V i)) ≤ c k := by
    let V := checkedListPower p L W k
    have h := checkedListPower_marginals p hp hp1 K hK hK1 hX W hl hr k
    exact grid_stateCheck_oneSided p hp hp1 M hM V hX ht h.1 h.2 hδ
  have htel := grid_checkAlong_telescope p hp hp1 L K hK2 W c hloc n
  have h0d : d 0 = ∑ i, blockDefect p M (W i) :=
    Fintype.sum_equiv Equiv.ulift _ _ fun _ => rfl
  have hstep := grid_checkPower_recurrences p hp hp1 M hM W hX ht hl hr hδ hM3
  have hds := (grid_check_defect_iteration d (h0d.trans_le hd) (fun k => (hstep k).1)).2.1
  have hdn (k : ℕ) : 0 ≤ d k := by
    exact sum_nonneg fun i _ => blockDefect_nonneg p hp1 hp M K hK hsq
      (fun x => (hM x).2) (checkedListPower p L W k i)
  have hcost := grid_prefix_sqrt_sum d hdn hds
  have hprefix : (∑ k ∈ range n, c k) ≤
      √(13 * 160 : ℝ) * (1 / 4096 : ℝ) + 4 * 160 * (1 / 4096 : ℝ) ^ 2 := by
    rw [← hn]
    simp only [c, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    linarith only [hcost]
  rw [grid_check_history_split p L K W n] at htel
  exact htel.trans hprefix

/-- M14 for the original product list. The supplied lower score is centered
against its *actual* checked norm, not a surrogate lower bound on that norm. -/
theorem grid_centered_outer_removal [DecidableEq N]
    (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    (W : I → Matrix N N ℂ) (hW : ∀ i, (W i).IsHermitian)
    {X : Matrix N N ℂ} (hX : X.PosDef) (ht : (X * X).trace.re = 1)
    (hcap : (X * X - ∑ i, W i * W i).PosSemidef)
    (hm : 1 - (1 / 4096 : ℝ) ≤ (∑ i, W i * W i).trace.re)
    (hδ : blockDefect p M X ≤ (1 / 4096 : ℝ) ^ 8) (hM3 : GridM3Budget p M X)
    (d : I → ℝ) (hd : ∀ i, 0 < d i) :
    let R := challengerRoot (∑ i, W i * W i) (X * X) (1 / 4096)
    let L (x : Q) := stateCheckFactor (fun a => CFC.sqrt (M x a)) X
    (∑ i, ∑ j, blockDefect p M (challengerPair W R i j)) ≤ 3 * (1 / 4096 : ℝ) ^ 2 →
    -(28 / 4096 : ℝ) ≤
      (∑ z : ((CheckPath Q A Unit 160 × (I × I)) × I),
        (outerWeight d z.1.2.1 z.1.2.2 z.2 - 1 / 2) *
          rectSquare (checkAlong p L 160 z.1.1 (challengerPair W R z.1.2.1 z.1.2.2) *
            X⁻¹ * W z.2)) →
    (∑ i, ∑ j, ∑ k, hsSquare (tripleProduct W X⁻¹ i j k)) / 2 - 1 / 25 <
      tripleOuter W X⁻¹ d := by
  generalize hn : (160 : ℕ) = n
  let R := challengerRoot (∑ i, W i * W i) (X * X) (1 / 4096)
  let K (x : Q) (a : A) := CFC.sqrt (M x a)
  let L (x : Q) := stateCheckFactor (K x) X
  let D := CheckPath Q A Unit n
  let P (z : I × I) := challengerPair W R z.1 z.2
  let V (z : I × I) := pairProduct W X⁻¹ z.1 z.2
  let U (z : D × (I × I)) := checkAlong p L n z.1 (P z.2)
  let C (i : I) := X⁻¹ * W i
  let w (z : (I × I) × I) := outerWeight d z.1.1 z.1.2 z.2 - 1 / 2
  dsimp only
  intro hdef hscore
  have hs : 0 < (1 / 4096 : ℝ) := by norm_num
  have hK (x : Q) (a : A) : (K x a).IsHermitian :=
    (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have hsq (x : Q) (a : A) : K x a * K x a = M x a :=
    CFC.sqrt_mul_sqrt_self _ ((hM x).1 a).nonneg
  have hK1 (x : Q) : ∑ a, K x a * K x a = 1 := by simpa only [hsq] using (hM x).2
  have hK2 (x : Q) : ∑ a, (K x a)ᴴ * K x a = 1 := by
    simpa only [(hK x _).eq] using hK1 x
  have hb := challengerPair_bounds W hW hX ht hcap hs
  have hl : (X * X - ∑ z, P z * (P z)ᴴ).PosSemidef := by
    simpa only [P, Fintype.sum_prod_type] using hb.1
  have hr : (X * X - ∑ z, (P z)ᴴ * P z).PosSemidef := by
    simpa only [P, Fintype.sum_prod_type] using hb.2.1
  have hcheck := grid_checkedPath_160_telescope p hp hp1 M hM P hX ht hl hr hδ hM3
    (by simpa only [P, Fintype.sum_prod_type] using hdef)
  rw [hn] at hcheck
  have hc' := challengerRoot_central_replacement W hW hX ht hcap hs
  have hc : √(∑ z, rectSquare (P z - V z)) ≤ √(1 / 4096 : ℝ) + 1 / 4096 := by
    refine le_trans (b := √(1 - (∑ i, W i * W i).trace.re) + 1 / 4096) ?_ ?_
    · simpa only [P, V, pairProduct, challengerPair, Fintype.sum_prod_type] using hc'
    · exact add_le_add (Real.sqrt_le_sqrt (by linarith only [hm])) le_rfl
  have hdist := checkedPair_distance_total p hp hp1 K hK2 L P V n hcheck hc
  have hdist' : √(∑ j : D × (I × I),
      rectSquare (U j - leftAlong p K n j.1 (V j.2))) < 3 / 100 :=
    hdist.trans_lt (by
      have h := grid_outer_telescope_constant
      linarith only [h])
  have hU : (∑ j, rectSquare (U j)) ≤ 1 := by
    have h := checkedListPower_marginals p hp hp1 K hK hK1 hX P hl hr n
    exact checkAlong_mass_of_marginal p L P ht n h.2
  have hC : (1 - ∑ i, C i * (C i)ᴴ).PosSemidef := state_append_cap W hW hX hcap
  have hV : (∑ j, rectSquare (V j)) ≤ 1 := by
    rw [Fintype.sum_prod_type]
    have htr := (Complex.nonneg_iff.mp hcap.trace_nonneg).1
    simp only [Matrix.trace_sub, Complex.sub_re, ht, sub_nonneg] at htr
    calc
      _ ≤ ∑ i, hsSquare (W i) := by
        refine sum_le_sum fun i _ => ?_
        simpa only [V, C, pairProduct, Matrix.mul_assoc, rectSquare, hsSquare] using
          hs_append_le C (W i) hC
      _ ≤ 1 := by
        simpa only [hsSquare, (hW _).eq, ← Complex.re_sum, ← Matrix.trace_sum] using htr
  have hw (z : (I × I) × I) : |w z| ≤ 1 / 2 := by
    have hpos : 0 < outerWeight d z.1.1 z.1.2 z.2 :=
      div_pos (hd _) (add_pos (add_pos (hd _) (hd _)) (hd _))
    have hle : outerWeight d z.1.1 z.1.2 z.2 ≤ 1 := by
      apply (div_le_one (add_pos (add_pos (hd _) (hd _)) (hd _))).mpr
      linarith only [hd z.1.1, hd z.1.2]
    change |outerWeight d z.1.1 z.1.2 z.2 - 1 / 2| ≤ 1 / 2
    exact abs_le.mpr ⟨by linarith only [hpos], by linarith only [hle]⟩
  have hs' := centered_history_score_transport p hp hp1 K hK2 C hC n w hw U V hU hV hdist'.le
  have hb' : -(28 / 4096 : ℝ) ≤
      ∑ j : (D × (I × I)) × I, w (j.1.2, j.2) * rectSquare (U j.1 * C j.2) := by
    simpa only [P, U, C, w, Matrix.mul_assoc] using hscore
  have hv : (∑ j : (I × I) × I, w j * rectSquare (V j.1 * C j.2)) =
      tripleOuter W X⁻¹ d - (∑ i, ∑ j, ∑ k, hsSquare (tripleProduct W X⁻¹ i j k)) / 2 := by
    simp only [Fintype.sum_prod_type, w, V, C, tripleOuter, tripleProduct, Matrix.mul_assoc,
      hsSquare, rectSquare, sub_mul, sum_sub_distrib, ← mul_sum]
    ring
  rw [hv] at hs'
  linarith only [hb', hs']

end Papers.LowTotalDegree.Grid
