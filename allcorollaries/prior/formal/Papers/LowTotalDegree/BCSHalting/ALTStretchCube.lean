module

public import Papers.LowTotalDegree.BCSHalting.ALTStretchScalar
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-! A finite-cube minimization bound with summable coordinate constants. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTStretchCube

open Set ALTStretchScalar
open scoped BigOperators

theorem exists_small_curvature {j : Type} [Fintype j] [DecidableEq j] [Nonempty j]
    (F : (j → ℝ) → ℝ) (L M : (j → ℝ) → j → ℝ)
    (B : j → ℝ) (t : ℝ) (hF : Continuous F)
    (hL : ∀ a i, 0 ≤ L a i ∧ L a i ≤ B i)
    (hF' : ∀ a i x, HasDerivAt (fun y => F (Function.update a i y))
      (L (Function.update a i x) i) x)
    (hL' : ∀ a i x, HasDerivAt (fun y => L (Function.update a i y) i)
      (2 * t * M (Function.update a i x) i) x) :
    ∃ a : j → ℝ, (∀ i, a i ∈ Ioo (-1 : ℝ) 1) ∧
      (2 * t) * (∑ i, M a i) ≤ (∑ i, B i) / 2 + 1 := by
  let c : ℝ := (Fintype.card j : ℝ)⁻¹
  have hj : 0 < (Fintype.card j : ℝ) := by exact_mod_cast Fintype.card_pos
  have hc : 0 < c := inv_pos.mpr hj
  let w (i : j) := B i / 2 + c
  let H (i : j) (x : ℝ) := (B i / 2) * x + w i * x ^ 2 / 2
  let G (a : j → ℝ) := F a - ∑ i, H i (a i)
  have hG : Continuous G := by unfold G H; fun_prop
  let K : Set (j → ℝ) := Icc (fun _ => -1) (fun _ => 1)
  have hK : IsCompact K := isCompact_Icc
  have hN : K.Nonempty := ⟨fun _ => 0, ⟨fun _ => by norm_num, fun _ => by norm_num⟩⟩
  obtain ⟨a, ha, hMax⟩ := hK.exists_isMaxOn hN hG.continuousOn
  have hAt (i : j) : a i ∈ Ioo (-1 : ℝ) 1 ∧ 2 * t * M a i ≤ w i := by
    let g (x : ℝ) := G (Function.update a i x)
    let g' (x : ℝ) := L (Function.update a i x) i - (B i / 2 + w i * x)
    have hga : IsMaxOn g (Icc (-1 : ℝ) 1) (a i) := by
      intro x hx
      have hNew : Function.update a i x ∈ K := by
        constructor <;> intro d <;> by_cases hd : d = i
        · subst d; simpa only [Function.update_self] using hx.1
        · simpa only [Function.update_of_ne hd] using ha.1 d
        · subst d; simpa only [Function.update_self] using hx.2
        · simpa only [Function.update_of_ne hd] using ha.2 d
      change G (Function.update a i x) ≤ G (Function.update a i (a i))
      rw [Function.update_eq_self]
      exact hMax hNew
    have hg' (x : ℝ) : HasDerivAt g (g' x) x := by
      have hP (y : ℝ) : (∑ d, H d (Function.update a i y d)) =
          H i y + ∑ d ∈ Finset.univ.erase i, H d (a d) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
        congr 1
        exact Finset.sum_congr rfl fun d hd => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hd)]
      simp only [g, G, hP]
      have h : HasDerivAt (H i) (B i / 2 + w i * x) x := by
        have hLin : HasDerivAt (fun y : ℝ => B i / 2 * y) (B i / 2) x := by
          simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul (B i / 2)
        have hSq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
          simpa using (hasDerivAt_id x).fun_pow 2
        have h2 : HasDerivAt (fun y : ℝ => w i * y ^ 2 / 2) (w i * x) x := by
          convert (hSq.const_mul (w i)).div_const 2 using 1
          ring
        exact hLin.add h2
      exact (hF' a i x).sub (h.add_const _)
    have hgg (x : ℝ) : HasDerivAt g' (2 * t * M (Function.update a i x) i - w i) x := by
      have hw : HasDerivAt (fun y : ℝ => B i / 2 + w i * y) (w i) x := by
        simpa only [id_eq, mul_one] using
          (((hasDerivAt_id x).const_mul (w i)).const_add (B i / 2))
      exact (hL' a i x).sub hw
    have hMid : a i ∈ Ioo (-1 : ℝ) 1 := by
      refine interior_of_endpoint_derivatives (by norm_num) ⟨ha.1 i, ha.2 i⟩ hga hg' ?_ ?_
        (continuous_iff_continuousAt.mpr fun x => (hgg x).continuousAt)
      · change 0 < L _ _ - (B i / 2 + w i * (-1))
        have h := (hL (Function.update a i (-1)) i).1
        dsimp [w]
        linarith
      · change L _ _ - (B i / 2 + w i * 1) < 0
        have h := (hL (Function.update a i 1) i).2
        dsimp [w]
        linarith
    refine ⟨hMid, ?_⟩
    have h := no_positive_second_at_max hMid hga hg' (hgg (a i))
    simpa only [Function.update_eq_self, sub_nonpos] using h
  refine ⟨a, fun i => (hAt i).1, ?_⟩
  calc
    _ = ∑ i, (2 * t) * M a i := Finset.mul_sum _ _ _
    _ ≤ ∑ i, w i := Finset.sum_le_sum fun i _ => (hAt i).2
    _ = _ := by
      simp only [w, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, c, mul_inv_cancel₀ hj.ne']

end Papers.LowTotalDegree.BCSHalting.ALTStretchCube
