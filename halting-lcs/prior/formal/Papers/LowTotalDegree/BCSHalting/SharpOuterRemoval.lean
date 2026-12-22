module

public import Papers.LowTotalDegree.BCSHalting.CenteredScore
public import Papers.LowTotalDegree.BCSHalting.SharpCheckTelescope
import Papers.LowTotalDegree.BCSHalting.CheckScalarStep
import Mathlib.Tactic

/-! Remove the checks in the centered outer score of the revised manuscript. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting

open Matrix Finset RevisedTensor
open scoped ComplexOrder MatrixOrder

variable {Q A N I : Type*} [Fintype Q] [Fintype A] [Fintype N] [Fintype I]
  [DecidableEq N]

set_option maxHeartbeats 1200000 in
-- This bridges the three indexed Hilbert–Schmidt estimates and the actual outer score.
theorem sharp_centered_outer_removal
    (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    (W : I → Matrix N N ℂ) (hW : ∀ i, (W i).IsHermitian)
    {X : Matrix N N ℂ} (hX : X.PosDef) (ht : (X * X).trace.re = 1)
    (hcap : (X * X - ∑ i, W i * W i).PosSemidef)
    (hm : 1 - (1 / 4096 : ℝ) ≤ (∑ i, W i * W i).trace.re)
    (hδ : blockDefect p M X ≤ (1 / 4096 : ℝ) ^ 8)
    (d : I → ℝ) (hd : ∀ i, 0 < d i) (n : ℕ) (hn : n ≤ 160) :
    let R := challengerRoot (∑ i, W i * W i) (X * X) (1 / 4096)
    let K (x : Q) (a : A) := CFC.sqrt (M x a)
    let L (x : Q) := stateCheckFactor (K x) X
    let P (z : I × I) := challengerPair W R z.1 z.2
    (∑ j ∈ range n, ∑ i, blockDefect p M (checkedListPower p L P j i)) ≤
      13 * (1 / 4096 : ℝ) ^ 2 →
    -28 * (1 / 4096 : ℝ) ≤
      (∑ z : (CheckPath Q A Unit n × (I × I)) × (I × (N × N)),
        (outerWeight d z.1.2.1 z.1.2.2 z.2.1 - 1 / 2) *
          Complex.normSq ((checkAlong p L n z.1.1
            (challengerPair W R z.1.2.1 z.1.2.2) * X⁻¹ * W z.2.1) z.2.2.1 z.2.2.2)) →
    -(4 / 100 : ℝ) <
      ∑ z : (I × I) × I, (outerWeight d z.1.1 z.1.2 z.2 - 1 / 2) *
        rectSquare (pairProduct W X⁻¹ z.1.1 z.1.2 * (X⁻¹ * W z.2)) := by
  classical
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
  have hcheck := sharp_checkedListPower_oneSided p hp hp1 M hM P hX ht hl hr hδ n hdef
  have hc' := challengerRoot_central_replacement W hW hX ht hcap hs
  have hc : √(∑ z, rectSquare (P z - V z)) ≤ √(1 / 4096 : ℝ) + 1 / 4096 := by
    refine le_trans (b := √(1 - (∑ i, W i * W i).trace.re) + 1 / 4096) ?_ ?_
    · simpa only [P, V, pairProduct, challengerPair, Fintype.sum_prod_type] using hc'
    · exact add_le_add (Real.sqrt_le_sqrt (by linarith only [hm])) le_rfl
  have hdist := checkedPair_distance_total p hp hp1 K hK2
    L P V n hcheck hc
  have hcast : (n : ℝ) ≤ 160 := by exact_mod_cast hn
  have hbnd : Real.sqrt (13 * n : ℝ) * (1 / 4096) + 4 * n * (1 / 4096 : ℝ) ^ 2 ≤
      Real.sqrt (13 * 160 : ℝ) * (1 / 4096) + 4 * 160 * (1 / 4096 : ℝ) ^ 2 := by
    gcongr
  have hdist' : √(∑ j : D × (I × I),
      rectSquare (U j - leftAlong p K n j.1 (V j.2))) ≤ 3 / 100 :=
    hdist.trans (le_of_lt (by linarith only [check_removal_margin, hbnd]))
  have hU : (∑ j, rectSquare (U j)) ≤ 1 := by
    have h := checkedListPower_marginals p hp hp1 K hK hK1
      hX P hl hr n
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
  have hw (z : (I × I) × I) : -(1 / 2 : ℝ) ≤ w z := by
    dsimp only [w, outerWeight]
    have hh := (div_pos (hd z.2) (add_pos (add_pos (hd z.1.1) (hd z.1.2)) (hd z.2))).le
    linarith only [hh]
  have hw1 (z : (I × I) × I) : w z ≤ (1 / 2 : ℝ) := by
    dsimp only [w, outerWeight]
    have hh : d z.2 / (d z.1.1 + d z.1.2 + d z.2) ≤ 1 :=
      (div_le_one (add_pos (add_pos (hd _) (hd _)) (hd _))).mpr
        (by linarith only [hd z.1.1, hd z.1.2])
    linarith only [hh]
  have hs' := centered_history_score_transport p hp hp1
    K hK2 C hC n w hw hw1 U V hU hV hdist'
  have hb' : -28 * (1 / 4096 : ℝ) ≤
      ∑ j : (D × (I × I)) × I, w (j.1.2, j.2) * rectSquare (U j.1 * C j.2) := by
    apply le_of_le_of_eq hscore
    calc
      _ = ∑ j : ((D × (I × I)) × I) × (N × N),
          w (j.1.1.2, j.1.2) * Complex.normSq ((U j.1.1 * C j.1.2) j.2.1 j.2.2) := by
        refine Fintype.sum_equiv (Equiv.prodAssoc _ _ _).symm _ _ ?_
        rintro ⟨j, i, a, b⟩
        exact congrArg (fun Y : Matrix N N ℂ => w (j.2, i) * Complex.normSq (Y a b))
          (Matrix.mul_assoc (U j) X⁻¹ (W i))
      _ = _ := by
        rw [Fintype.sum_prod_type]
        exact sum_congr rfl fun j _ => by
          rw [rectSquare_entries, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_comm]
          exact sum_congr rfl fun b _ => by rw [Finset.mul_sum]
  change -(4 / 100 : ℝ) < ∑ j : (I × I) × I, w j * rectSquare (V j.1 * C j.2)
  linarith only [hb', hs']

omit [Fintype Q] [Fintype A] in
theorem sharp_centered_four_copy (W : I → Matrix N N ℂ)
    (hW : ∀ i, (W i).IsHermitian) {X : Matrix N N ℂ} (hX : X.PosDef)
    (ht : (X * X).trace.re = 1)
    (hcap : (X * X - ∑ i, W i * W i).PosSemidef)
    (hm : 1 - (1 / 4096 : ℝ) ≤ (∑ i, W i * W i).trace.re)
    (d : I → ℝ) (hd : ∀ i, 0 < d i) :
    (∑ z : (I × I) × I, (outerWeight d z.1.1 z.1.2 z.2 - 1 / 2) *
        rectSquare (pairProduct W X⁻¹ z.1.1 z.1.2 * (X⁻¹ * W z.2))) ≤
      -(4 / 100 : ℝ) := by
  let n₂ := ∑ i, ∑ j, hsSquare (pairProduct W X⁻¹ i j)
  let n₃ := ∑ i, ∑ j, ∑ k, hsSquare (tripleProduct W X⁻¹ i j k)
  have hbound := (four_copy_bound_of_marginal W hW hX ht d hd hcap).2
  change tripleOuter W X⁻¹ d ≤ n₃ / 2 - n₂ ^ 2 / 16 at hbound
  have hmass := (state_pair_triple_mass W hW hX ht hcap).1
  change 2 * (∑ i, W i * W i).trace.re - 1 ≤ n₂ at hmass
  have hn : 1 - 2 * (1 / 4096 : ℝ) ≤ n₂ := by linarith only [hm, hmass]
  have hs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 - 2 * (1 / 4096 : ℝ)) hn 2
  have he : (∑ z : (I × I) × I, (outerWeight d z.1.1 z.1.2 z.2 - 1 / 2) *
        rectSquare (pairProduct W X⁻¹ z.1.1 z.1.2 * (X⁻¹ * W z.2))) =
      tripleOuter W X⁻¹ d - n₃ / 2 := by
    simp only [Fintype.sum_prod_type, sub_mul, sum_sub_distrib, tripleOuter, n₃,
      pairProduct, tripleProduct, Matrix.mul_assoc, hsSquare, rectSquare]
    simp only [div_eq_mul_inv, one_mul]
    conv_rhs => rw [mul_comm _ ((2 : ℝ)⁻¹)]
    simp only [Finset.mul_sum]
  rw [he]
  linarith only [hbound, hs]

end Papers.LowTotalDegree.BCSHalting
