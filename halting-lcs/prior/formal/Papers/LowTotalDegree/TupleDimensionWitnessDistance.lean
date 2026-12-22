module

public import Papers.LowTotalDegree.TupleIndividualCode
import Mathlib.Tactic

/-! Sharpness witness: every first-axis fiber has at most `d+1`
agreements with a genuine individual-degree-`d) word. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple.DimensionWitness

open Finset DiagonalSampling MvPolynomial

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m d : ℕ}

local notation "Pt" => (Fin (m + 1) → F)
local notation "q" => Fintype.card F

omit [Field F] [DecidableEq F] in
theorem avg_first_axis (f : Pt → ℝ) :
    avg univ (fun y : Fin m → F => avg univ (fun t : F => f (Fin.cons t y))) = avg univ f := by
  let e : ((Fin m → F) × F) ≃ Pt :=
    (Equiv.prodComm _ _).trans (Fin.consEquiv (fun _ => F))
  have hs := e.sum_comp f
  have hc := Fintype.card_congr e
  rw [Fintype.sum_prod_type] at hs
  rw [Fintype.card_prod] at hc
  simp only [avg, card_univ, ← sum_div, div_div, Nat.cast_mul, ← hc]
  rw [mul_comm (q : ℝ), ← hs]
  rfl

/-- The checked degree of the actual specialization on a first-axis line. -/
noncomputable def specializeFirst (p : MvPolynomial (Fin (m + 1)) F) (y : Fin m → F) :
    Polynomial F :=
  Polynomial.map (eval y) (finSuccEquiv F m p)

omit [Fintype F] [DecidableEq F] in
theorem specializeFirst_degree (p : MvPolynomial (Fin (m + 1)) F) (y : Fin m → F) :
    (specializeFirst p y).natDegree ≤ p.degreeOf 0 := by
  unfold specializeFirst
  exact Polynomial.natDegree_map_le.trans_eq (natDegree_finSuccEquiv p)

omit [Fintype F] [DecidableEq F] in
theorem specializeFirst_eval (p : MvPolynomial (Fin (m + 1)) F) (y : Fin m → F) (t : F) :
    (specializeFirst p y).eval t = eval (Fin.cons t y) p :=
  (eval_eq_eval_mv_eval' y t p).symm

/-- The first-axis restriction of any candidate has at most `d+1` agreements. -/
theorem first_axis_agreement_count (p : MvPolynomial (Fin (m + 1)) F) (hdeg : p.degreeOf 0 ≤ d)
    (y : Fin m → F) :
    (univ.filter fun t : F => eval (Fin.cons t y) p = t ^ (d + 1)).card ≤ d + 1 := by
  let P := specializeFirst p y
  let Q : Polynomial F := Polynomial.X ^ (d + 1)
  have hP : P.natDegree ≤ d := (specializeFirst_degree p y).trans hdeg
  have hQ : Q.natDegree = d + 1 := Polynomial.natDegree_X_pow _
  have hne : P ≠ Q := by
    intro e
    rw [e, hQ] at hP
    omega
  simpa only [P, Q, specializeFirst_eval, Polynomial.eval_pow, Polynomial.eval_X]
    using card_agree_le (hP.trans (Nat.le_succ _)) hQ.le hne

omit [DecidableEq F] in
theorem false_fraction_complement (s : F → Prop) [DecidablePred s] :
    avg univ (fun t : F => if ¬s t then (1 : ℝ) else 0) =
      1 - ((univ.filter s).card : ℝ) / q := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset F)) s
  rw [card_univ] at h
  have hr : ((univ.filter s).card : ℝ) + ((univ.filter fun t => ¬s t).card : ℝ) = q := by
    exact_mod_cast h
  simp only [avg, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, card_univ]
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp
  linarith only [hr]

/-- The paragraph's exact lower bound: any polynomial of individual degree
at most `d` (in fact, only the first-coordinate bound is needed) differs
from the submitted point table on at least this fraction. -/
theorem point_distance_lower (p : MvPolynomial (Fin (m + 1)) F) (hd : p.degreeOf 0 ≤ d) :
    1 - (d + 1 : ℕ) / (q : ℝ) ≤
      avg univ (fun x : Pt => if eval x p ≠ x 0 ^ (d + 1) then (1 : ℝ) else 0) := by
  have hu (y : Fin m → F) : 1 - (d + 1 : ℕ) / (q : ℝ) ≤
      avg univ (fun t : F => if eval (Fin.cons t y) p ≠ t ^ (d + 1) then (1 : ℝ) else 0) := by
    rw [false_fraction_complement]
    exact sub_le_sub_left (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (first_axis_agreement_count p hd y)) (by positivity)) _
  rw [← avg_first_axis]
  simp only [Fin.cons_zero]
  calc
    _ = avg (univ : Finset (Fin m → F)) (fun _ => 1 - (d + 1 : ℕ) / (q : ℝ)) :=
      (avg_const univ_nonempty _).symm
    _ ≤ _ := avg_mono _ fun y _ => hu y

end Papers.LowTotalDegree.Tuple.DimensionWitness
