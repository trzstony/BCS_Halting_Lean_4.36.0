module

public import Papers.LowTotalDegree.TuplePolynomialSplit
import Mathlib.Tactic

/-! The root estimate behind the offending-coordinate test. The predictor can
return any low-degree polynomial in the hidden coordinate, rather than just
a scalar. Its whole polynomial may depend on every visible coordinate. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset DiagonalSampling MvPolynomial

variable {F : Type} [Field F] [Fintype F] {m n d D : ℕ}

local notation "Y" => (Fin m → F)
local notation "Z" => (Fin n → F)
local notation "Bi" => MvPolynomial (Fin n) (MvPolynomial (Fin m) F)

omit [Fintype F] in
private theorem map_total_degree (P : Bi) (y : Y) :
    (MvPolynomial.map (eval y) P).totalDegree ≤ P.totalDegree := by
  rw [totalDegree_eq, totalDegree_eq]
  exact sup_mono (support_map_subset (eval y) P)

open scoped Classical in
/-- The two exceptional probabilities actually add to at most `D/q`, since
the leading coefficient and its monomial share the total-degree budget. In
particular this yields the manuscript's weaker `(1-D/q)^2` mismatch bound. -/
theorem hidden_axis_prediction_bound (P : Bi) (hdep : d < P.totalDegree)
    (hbudget : ∀ a ∈ P.support, (P.coeff a).totalDegree + a.sum (fun _ k => k) ≤ D)
    (predict : Y → MvPolynomial (Fin n) F) (hlegal : ∀ y, (predict y).totalDegree ≤ d) :
    avg univ (fun y : Y => avg univ (fun z : Z =>
      if eval z (MvPolynomial.map (eval y) P) = eval z (predict y) then 1 else 0)) ≤
      (D : ℝ) / Fintype.card F := by
  classical
  have hs : P.support.Nonempty := by
    by_contra hn
    have hP := support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp hn)
    simp [hP] at hdep
  obtain ⟨a, ha, he⟩ := exists_mem_eq_sup P.support hs (fun a => a.sum (fun _ k => k))
  change P.totalDegree = _ at he
  have hc : P.coeff a ≠ 0 := mem_support_iff.mp ha
  have hq : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hu (y : Y) :
      avg univ (fun z : Z =>
        if eval z (MvPolynomial.map (eval y) P) = eval z (predict y) then 1 else 0) ≤
        (if eval y (P.coeff a) = 0 then 1 else 0) + (P.totalDegree : ℝ) / Fintype.card F := by
    by_cases hy : eval y (P.coeff a) = 0
    · have hb : avg univ (fun z : Z =>
          if eval z (MvPolynomial.map (eval y) P) = eval z (predict y) then 1 else 0) ≤ 1 := by
        calc
          _ ≤ avg (univ : Finset Z) (fun _ => 1) := avg_mono _ fun z _ => by split <;> norm_num
          _ = 1 := avg_const univ_nonempty _
      simpa only [hy, ite_true] using hb.trans (le_add_of_nonneg_right (by positivity))
    · let r := MvPolynomial.map (eval y) P - predict y
      have hdep' : d < a.sum (fun _ k => k) := by rwa [← he]
      have hz : (predict y).coeff a = 0 :=
        coeff_eq_zero_of_totalDegree_lt ((hlegal y).trans_lt hdep')
      have hr : r ≠ 0 := by
        intro er
        have er' := congrArg (fun p : MvPolynomial (Fin n) F => p.coeff a) er
        exact hy (by simpa [r, coeff_sub, coeff_map, hz] using er')
      have hdeg := (totalDegree_sub _ _).trans
        (max_le (map_total_degree P y) ((hlegal y).trans hdep.le))
      have hb := (roots_avg_le hr).trans
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hdeg) hq.le)
      simpa only [r, map_sub, sub_eq_zero, hy, ite_false, zero_add] using hb
  have hb := avg_mono (univ : Finset Y) (fun y _ => hu y)
  rw [avg_add, avg_const univ_nonempty] at hb
  have hdeg : ((P.coeff a).totalDegree : ℝ) + P.totalDegree ≤ D := by
    rw [he]
    exact_mod_cast hbudget a ha
  calc
    _ ≤ _ := hb
    _ ≤ ((P.coeff a).totalDegree : ℝ) / Fintype.card F + (P.totalDegree : ℝ) / Fintype.card F :=
      add_le_add (roots_avg_le hc) le_rfl
    _ ≤ _ := by rw [← add_div]; exact div_le_div_of_nonneg_right hdeg hq.le

open scoped Classical in
theorem hidden_axis_prediction_actual (p : MvPolynomial (Fin n ⊕ Fin m) F) (hp : p.totalDegree ≤ D)
    (hdep : d < (sumAlgEquiv F (Fin n) (Fin m) p).totalDegree)
    (predict : Y → MvPolynomial (Fin n) F) (hlegal : ∀ y, (predict y).totalDegree ≤ d) :
    avg univ (fun y : Y => avg univ (fun z : Z =>
      if eval (Sum.elim z y) p = eval z (predict y) then 1 else 0)) ≤
      (D : ℝ) / Fintype.card F := by
  simpa only [split_eval] using hidden_axis_prediction_bound (sumAlgEquiv F (Fin n) (Fin m) p) hdep
    (fun _ ha => (split_degree_budget p ha).trans hp) predict hlegal

end Papers.LowTotalDegree.Tuple
