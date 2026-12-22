module

public import Papers.LowTotalDegree.RevisedTensor.OuterError
import Mathlib.Tactic

/-! Remove the checks and the central root in the true outer score (M14). -/

@[expose] public section
namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset
open scoped ComplexOrder MatrixOrder

variable {Q A N I S G : Type*} [Fintype Q] [Fintype A] [Fintype N] [Fintype I]
  [Fintype S] [Fintype G] [DecidableEq N] [DecidableEq A]

set_option maxHeartbeats 1200000 in
-- This bridges the three indexed Hilbert–Schmidt estimates and the actual outer score.
theorem checked_outer_removal
    (law : CommonBlockLaw S Q) (f : S → Q → G → A) (B : S → G → Matrix N N ℂ)
    (hB : ∀ s, Comparison.IsPOVM (B s))
    (hcoll : ∀ s z g k, f s z g ≠ f s z k →
      (∑ x, if f s x g = f s x k then law.joint s z x else 0) ≤
        (∑ x, law.joint s z x) / 2)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    (havg : ∀ x a, (∑ s, (law.marginal s x : ℂ) •
        ∑ g ∈ univ.filter (fun g => f s x g = a), B s g) = (law.point x : ℂ) • M x a)
    (W : I → Matrix N N ℂ) (hW : ∀ i, (W i).IsHermitian)
    {X : Matrix N N ℂ} (hX : X.PosDef) (ht : (X * X).trace.re = 1)
    (hcap : (X * X - ∑ i, W i * W i).PosSemidef)
    (hm : 1 - (1 / 100000 : ℝ) ≤ (∑ i, W i * W i).trace.re)
    (hδ : blockDefect law.point M X ≤ (1 / 100000 : ℝ) ^ 8)
    (d : I → ℝ) (hd : ∀ i, 0 < d i) (n : ℕ) (hn : n ≤ 90) :
    let R := challengerRoot (∑ i, W i * W i) (X * X) (1 / 100000)
    let K (x : Q) (a : A) := CFC.sqrt (M x a)
    let L (x : Q) := stateCheckFactor (K x) X
    (∑ i, ∑ j, blockDefect law.point M (challengerPair W R i j)) ≤
      3 * (1 / 100000 : ℝ) ^ 2 →
    (49 / 100 : ℝ) <
      (∑ z : (CheckPath Q A Unit n × (I × I)) × (I × (N × N)),
        outerWeight d z.1.2.1 z.1.2.2 z.2.1 *
          Complex.normSq ((checkAlong law.point L n z.1.1
            (challengerPair W R z.1.2.1 z.1.2.2) * X⁻¹ * W z.2.1) z.2.2.1 z.2.2.2)) →
    (480 : ℝ) / 1000 < tripleOuter W X⁻¹ d := by
  let R := challengerRoot (∑ i, W i * W i) (X * X) (1 / 100000)
  let K (x : Q) (a : A) := CFC.sqrt (M x a)
  let L (x : Q) := stateCheckFactor (K x) X
  let D := CheckPath Q A Unit n
  let P (z : I × I) := challengerPair W R z.1 z.2
  let V (z : I × I) := pairProduct W X⁻¹ z.1 z.2
  let U (z : D × (I × I)) := checkAlong law.point L n z.1 (P z.2)
  let C (i : I) := X⁻¹ * W i
  let w (z : (I × I) × I) := outerWeight d z.1.1 z.1.2 z.2
  dsimp only
  intro hdef hscore
  have hs : 0 < (1 / 100000 : ℝ) := by norm_num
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
  have hcheck := checkedListPower_oneSided law f B hB hcoll M hM havg P hX ht hl hr hδ
    (by simpa only [P, Fintype.sum_prod_type] using hdef) n
  have hc' := challengerRoot_central_replacement W hW hX ht hcap hs
  have hc : √(∑ z, rectSquare (P z - V z)) ≤ √(1 / 100000 : ℝ) + 1 / 100000 := by
    refine le_trans (b := √(1 - (∑ i, W i * W i).trace.re) + 1 / 100000) ?_ ?_
    · simpa only [P, V, pairProduct, challengerPair, Fintype.sum_prod_type] using hc'
    · exact add_le_add (Real.sqrt_le_sqrt (by linarith only [hm])) le_rfl
  have hdist := checkedPair_distance_total law.point law.point_nonneg law.point_total K hK2
    L P V n hcheck hc
  have hcast : (n : ℝ) ≤ 90 := by exact_mod_cast hn
  have hbudget := mul_le_mul_of_nonneg_right hcast
    (show 0 ≤ 2 * (1 / 100000 : ℝ) + 4 * (1 / 100000 : ℝ) ^ 2 by positivity)
  have hdist' : √(∑ j : D × (I × I),
      rectSquare (U j - leftAlong law.point K n j.1 (V j.2))) ≤ 5 / 1000 :=
    hdist.trans (le_of_lt (by linarith only [hbudget, outer_removal_constant]))
  have hU : (∑ j, rectSquare (U j)) ≤ 1 := by
    have h := checkedListPower_marginals law.point law.point_nonneg law.point_total K hK hK1
      hX P hl hr n
    exact checkAlong_mass_of_marginal law.point L P ht n h.2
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
  have hw (z : (I × I) × I) : 0 ≤ w z :=
    (div_pos (hd _) (add_pos (add_pos (hd _) (hd _)) (hd _))).le
  have hw1 (z : (I × I) × I) : w z ≤ 1 := by
    apply (div_le_one (add_pos (add_pos (hd _) (hd _)) (hd _))).mpr
    linarith only [hd z.1.1, hd z.1.2]
  have hs' := weighted_history_score_transport law.point law.point_nonneg law.point_total
    K hK2 C hC n w hw hw1 U V hU hV hdist'
  have hb' : (49 / 100 : ℝ) <
      ∑ j : (D × (I × I)) × I, w (j.1.2, j.2) * rectSquare (U j.1 * C j.2) := by
    apply lt_of_lt_of_eq hscore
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
  have hv : (∑ j : (I × I) × I, w j * rectSquare (V j.1 * C j.2)) =
      tripleOuter W X⁻¹ d := by
    simp only [Fintype.sum_prod_type, w, V, C, tripleOuter, tripleProduct, Matrix.mul_assoc,
      hsSquare, rectSquare]
  rw [hv] at hs'
  linarith only [hb', hs']

end Papers.LowTotalDegree.RevisedTensor
