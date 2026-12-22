module

public import Papers.LowTotalDegree.TuplePrediction
import Mathlib.Tactic

/-! Prediction of an honest polynomial with hidden coordinates. For an iterated
polynomial in the hidden block with coefficients in the visible block, the global
total-degree budget bounds the two Schwartz–Zippel exceptions by (d/q) in total. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset DiagonalSampling MvPolynomial

variable {F : Type} [Field F] [Fintype F]
variable {m n d : ℕ}

local notation "Y" => (Fin m → F)
local notation "Z" => (Fin n → F)
local notation "Bi" => MvPolynomial (Fin n) (MvPolynomial (Fin m) F)

open scoped Classical in
theorem roots_avg_le {p : MvPolynomial (Fin m) F} (hp : p ≠ 0) :
    avg univ (fun y : Y => if eval y p = 0 then 1 else 0) ≤
      (p.totalDegree : ℝ) / Fintype.card F := by
  classical
  calc
    _ = ((univ.filter fun y : Y => eval y p = 0).card : ℝ) / (Fintype.card F : ℝ) ^ m := by
      simp only [avg, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, card_univ,
        Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    _ ≤ _ := root_fraction_le hp

omit [Fintype F] in
private theorem specialized_degree (P : Bi) (y : Y) :
    (MvPolynomial.map (eval y) P).totalDegree ≤ P.totalDegree := by
  classical
  rw [totalDegree_eq, totalDegree_eq]
  exact sup_mono (support_map_subset (eval y) P)

open scoped Classical in
/-- Any fixed proposed value at each visible input has success at most (d/q)
when the polynomial depends on the hidden block. The proof splits the total
degree budget into the outer monomial degree and the degree of its coefficient. -/
theorem hidden_prediction_bound (P : Bi) (hdep : 0 < P.totalDegree)
    (hbudget : ∀ a ∈ P.support, (P.coeff a).totalDegree + a.sum (fun _ k => k) ≤ d)
    (predict : Y → F) :
    avg univ (fun y : Y => avg univ (fun z : Z =>
      if eval z (MvPolynomial.map (eval y) P) = predict y then 1 else 0)) ≤
      (d : ℝ) / Fintype.card F := by
  classical
  have hs : P.support.Nonempty := by
    by_contra h
    have hp0 : P = 0 := support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp h)
    simp [hp0] at hdep
  obtain ⟨a, ha, he⟩ := exists_mem_eq_sup P.support hs (fun a => a.sum (fun _ k => k))
  change P.totalDegree = _ at he
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, Finsupp.sum_zero_index] at he
    omega
  have hc : P.coeff a ≠ 0 := mem_support_iff.mp ha
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hle (y : Y) :
      avg univ (fun z : Z => if eval z (MvPolynomial.map (eval y) P) = predict y then 1 else 0) ≤
        (if eval y (P.coeff a) = 0 then 1 else 0) + (P.totalDegree : ℝ) / Fintype.card F := by
    by_cases hy : eval y (P.coeff a) = 0
    · have hu : avg univ
          (fun z : Z => if eval z (MvPolynomial.map (eval y) P) = predict y then 1 else 0) ≤ 1 := by
        calc
          _ ≤ avg (univ : Finset Z) (fun _ => 1) := avg_mono _ fun z _ => by split <;> norm_num
          _ = 1 := avg_const univ_nonempty _
      simpa only [hy, ite_true] using hu.trans (le_add_of_nonneg_right (by positivity))
    · let r := MvPolynomial.map (eval y) P - C (predict y)
      have hr : r ≠ 0 := by
        intro e
        apply hy
        have hh := congrArg (fun r : MvPolynomial (Fin n) F => r.coeff a) e
        simpa [r, coeff_sub, coeff_map, coeff_C_of_ne_zero ha0] using hh
      have hroot := roots_avg_le hr
      simp only [r, map_sub, eval_C, sub_eq_zero] at hroot
      have hdeg : (r.totalDegree : ℝ) ≤ P.totalDegree := by
        exact_mod_cast (totalDegree_sub_C_le _ _).trans (specialized_degree P y)
      simpa only [hy, ite_false, zero_add] using hroot.trans
        (div_le_div_of_nonneg_right hdeg hq.le)
  have h := avg_mono (univ : Finset Y) (fun y _ => hle y)
  rw [avg_add, avg_const univ_nonempty] at h
  have hd : ((P.coeff a).totalDegree : ℝ) + P.totalDegree ≤ d := by
    rw [he]
    exact_mod_cast hbudget a ha
  calc
    _ ≤ _ := h
    _ ≤ ((P.coeff a).totalDegree : ℝ) / Fintype.card F + (P.totalDegree : ℝ) / Fintype.card F :=
      add_le_add (roots_avg_le hc) le_rfl
    _ ≤ _ := by rw [← add_div]; exact div_le_div_of_nonneg_right hd hq.le

end Papers.LowTotalDegree.Tuple
