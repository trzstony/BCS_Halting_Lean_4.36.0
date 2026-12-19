module

public import Papers.LowTotalDegree.TupleAcceptance
public import Papers.LowTotalDegree.TuplePredictionChain
import Mathlib.Tactic

/-! Distinct total-degree polynomials disagree on a fraction (1-d/q) of
uniform points. Therefore the averaged point comparison of two polynomial
measurements controls their final answer comparison, on the unchanged state. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset MvPolynomial Matrix Cslib.Quantum DiagonalSampling StrategyMatrix
open scoped ComplexOrder Kronecker

variable {F G A ι κ : Type} [Field F] [Fintype F] [Fintype G]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {m d : ℕ}

local notation "Pt" => (Fin m → F)
local notation "Poly" => MvPolynomial (Fin m) F
local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ

open scoped Classical in
theorem polynomial_evaluation_gap {p q : Poly}
    (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d) (hne : p ≠ q) :
    1 - (d : ℝ) / Fintype.card F ≤
      avg univ (fun x : Pt => if eval x p ≠ eval x q then 1 else 0) := by
  have h0 : p - q ≠ 0 := sub_ne_zero.mpr hne
  have hd : (p - q).totalDegree ≤ d := (totalDegree_sub _ _).trans (max_le hp hq)
  have hz := (roots_avg_le h0).trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hd)
    (Nat.cast_nonneg _))
  simp only [map_sub, sub_eq_zero] at hz
  have hsum : avg univ (fun x : Pt => if eval x p = eval x q then 1 else 0) +
      avg univ (fun x : Pt => if eval x p ≠ eval x q then 1 else 0) = 1 := by
    rw [← avg_add]
    have hf : (fun x : Pt => (if eval x p = eval x q then (1 : ℝ) else 0) +
        (if eval x p ≠ eval x q then 1 else 0)) = (fun _ : Pt => (1 : ℝ)) := by
      funext x
      by_cases e : eval x p = eval x q <;> simp [e]
    rw [hf, avg_const univ_nonempty]
  linarith only [hsum, hz]

private theorem avg_univ_sum {Z K : Type} [Fintype Z] [Fintype K] (f : Z → K → ℝ) :
    avg univ (fun z => ∑ k, f z k) = ∑ k, avg univ (fun z => f z k) := by
  simp only [avg, ← Finset.sum_div]
  rw [Finset.sum_comm (s := (univ : Finset Z)) (t := (univ : Finset K))]

open scoped Classical in
/-- One cross-seed answer disagreement can be inferred from the point comparison
of the two corresponding polynomials, which do not see the checked point.
Equal polynomials give equal decoded answers under the common readout function. -/
theorem decoded_cross_seed_gap {ρ : Density} (hρ : ρ.PosSemidef)
    (M : POVM G ι) (N : POVM G κ) (p : G → Poly) (hp : ∀ g, (p g).totalDegree ≤ d)
    (read : Poly → A) :
    (1 - (d : ℝ) / Fintype.card F) * MixedBlock.prob ρ M N (fun g h => read (p g) ≠ read (p h)) ≤
      avg univ (fun x : Pt => MixedBlock.prob ρ M N (fun g h => eval x (p g) ≠ eval x (p h))) := by
  classical
  let w := fun g h => (((M.effect g ⊗ₖ N.effect h) * ρ).trace).re
  let e := fun x g h => if eval x (p g) ≠ eval x (p h) then (1 : ℝ) else 0
  have hW (g h : G) : 0 ≤ w g h := BCSHalting.RecoveryDistance.pair_mass_nonneg hρ M N g h
  have hsum : avg univ (fun x : Pt => MixedBlock.prob ρ M N (fun g h =>
      eval x (p g) ≠ eval x (p h))) = ∑ g, ∑ h, w g h * avg univ (fun x => e x g h) := by
    calc
      _ = avg univ (fun x : Pt => ∑ g, ∑ h, w g h * e x g h) := by
        refine congrArg (avg (univ : Finset Pt)) (funext fun x => ?_)
        unfold MixedBlock.prob
        refine sum_congr rfl fun g _ => sum_congr rfl fun h _ => ?_
        simp only [w, e]
        split_ifs <;> simp
      _ = _ := by
        rw [avg_univ_sum]
        refine sum_congr rfl fun g _ => ?_
        rw [avg_univ_sum]
        exact sum_congr rfl fun h _ => avg_scale _ _ _
  rw [hsum, MixedBlock.prob, mul_sum]
  simp_rw [mul_sum]
  refine sum_le_sum fun g _ => sum_le_sum fun h _ => ?_
  by_cases hg : read (p g) = read (p h)
  · simp only [hg, ne_eq, not_true_eq_false, ite_false, mul_zero]
    exact mul_nonneg (hW g h) (avg_nonneg _ fun x _ => by unfold e; split_ifs <;> norm_num)
  · rw [ite_eq_left hg, mul_comm]
    exact mul_le_mul_of_nonneg_left
      (polynomial_evaluation_gap (hp g) (hp h) (fun e => hg (congrArg read e))) (hW g h)

end Papers.LowTotalDegree.Tuple
