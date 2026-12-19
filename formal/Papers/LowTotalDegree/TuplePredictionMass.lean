module

public import Papers.LowTotalDegree.TuplePolynomialSplit
public import Papers.LowTotalDegree.TupleLineExperiment
import Mathlib.Tactic

/-! The prediction check charges the mass of polynomial outcomes with an outside
variable. This combines the hidden-variable root estimate with the exact quantum
marginal, rather than assuming the answer can see the hidden point. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset DiagonalSampling MvPolynomial Matrix Cslib.Quantum
open scoped ComplexOrder Kronecker

variable {F G : Type} [Field F] [Fintype F] [Fintype G] {m n d : ℕ}

local notation "Y" => (Fin m → F)
local notation "Z" => (Fin n → F)
local notation "Poly" => MvPolynomial (Fin n ⊕ Fin m) F

open scoped Classical in
/-- Conditional success of a fixed proposal on the hidden point. -/
noncomputable def score (p : Poly) (y : Y) (b : F) : ℝ :=
  avg univ (fun z : Z => if eval (Sum.elim z y) p = b then 1 else 0)

theorem score_le_one (p : Poly) (y : Y) (b : F) : score p y b ≤ 1 := by
  classical
  calc
    _ ≤ avg (univ : Finset Z) (fun _ => 1) := avg_mono _ fun z _ => by split <;> norm_num
    _ = 1 := avg_const univ_nonempty _

/-- A finite family of legal polynomials with fixed-mass outcome law. Every prediction
is independent of the hidden coordinates, but its joint law with the polynomial may
depend arbitrarily on the public coordinates. -/
theorem prediction_mass_bound (p : G → Poly) (degree : ∀ g, (p g).totalDegree ≤ d)
    (bad : Finset G) (hbad : ∀ g ∈ bad, 0 < (sumAlgEquiv F (Fin n) (Fin m) (p g)).totalDegree)
    (joint : G → Y → F → ℝ) (hn : ∀ g y b, 0 ≤ joint g y b)
    (mass : G → ℝ) (hm : ∀ g y, ∑ b, joint g y b = mass g) :
    (1 - (d : ℝ) / Fintype.card F) * ∑ g ∈ bad, mass g ≤
      avg univ (fun y : Y => ∑ g, ∑ b, joint g y b * (1 - score (p g) y b)) := by
  classical
  let err := fun g y => ∑ b, joint g y b * (1 - score (p g) y b)
  have he0 (g : G) (y : Y) : 0 ≤ err g y :=
    sum_nonneg fun b _ => mul_nonneg (hn g y b) (sub_nonneg.mpr (score_le_one (p g) y b))
  have he (g : G) (hg : g ∈ bad) :
      (1 - (d : ℝ) / Fintype.card F) * mass g ≤ avg univ (err g) := by
    have hx (y : Y) : ∃ b : F, ∀ b' : F, score (p g) y b' ≤ score (p g) y b := by
      obtain ⟨b, _, hb⟩ := exists_max_image univ (score (p g) y) univ_nonempty
      exact ⟨b, fun b' => hb b' (mem_univ _)⟩
    choose best hb using hx
    have hbest := hidden_prediction_actual (p g) (degree g) (hbad g hg) best
    have hf (y : Y) : mass g * (1 - score (p g) y (best y)) ≤ err g y := by
      rw [← hm g y, sum_mul]
      exact sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (by linarith [hb y b]) (hn g y b)
    have h := avg_mono univ (fun y _ => hf y)
    have hmean : avg univ (fun y : Y => 1 - score (p g) y (best y)) =
        1 - avg univ (fun y : Y => score (p g) y (best y)) := by
      calc
        _ = avg (univ : Finset Y) (fun _ => 1) -
            avg univ (fun y : Y => score (p g) y (best y)) := by
          simp only [avg, sum_sub_distrib, sub_div]
        _ = _ := by rw [avg_const univ_nonempty]
    rw [avg_scale, hmean] at h
    have hm0 : 0 ≤ mass g := by
      rw [← hm g 0]
      exact sum_nonneg fun b _ => hn g 0 b
    refine le_trans ?_ h
    rw [mul_comm _ (mass g)]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hbest 1) hm0
  calc
    _ ≤ ∑ g ∈ bad, avg univ (err g) := by
      rw [mul_sum]
      exact sum_le_sum he
    _ ≤ ∑ g, avg univ (err g) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun g _ _ => avg_nonneg _ fun y _ => he0 g y
    _ = _ := by simp only [avg, ← sum_div, err]; exact congrArg (· / _) sum_comm

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ

noncomputable def born (ρ : Density) (M : POVM F ι) (Q : POVM G κ) (g : G) (b : F) : ℝ :=
  (((M.effect b ⊗ₖ Q.effect g) * ρ).trace).re

omit [Field F] in
theorem born_sum_prediction (ρ : Density) (M : POVM F ι) (Q : POVM G κ) (g : G) :
    ∑ b, born ρ M Q g b = (((1 ⊗ₖ Q.effect g) * ρ).trace).re := by
  have hk : ∑ b, M.effect b ⊗ₖ Q.effect g = (∑ b, M.effect b) ⊗ₖ Q.effect g := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul]
  simp only [born, ← Complex.re_sum, ← trace_sum, ← Matrix.sum_mul, hk, M.sum_effect]

/-- Applying the mass bound to the strategy's actual Born probabilities proves
that the prediction mismatch must include the fraction (1-d/q) of the mass
with a hidden-variable polynomial. The state and both measurements are unchanged. -/
theorem quantum_prediction_mass (ρ : Density) (hρ : ρ.PosSemidef)
    (M : Y → POVM F ι) (Q : POVM G κ)
    (p : G → Poly) (degree : ∀ g, (p g).totalDegree ≤ d)
    (bad : Finset G) (hbad : ∀ g ∈ bad, 0 < (sumAlgEquiv F (Fin n) (Fin m) (p g)).totalDegree) :
    (1 - (d : ℝ) / Fintype.card F) *
      ∑ g ∈ bad, (((1 ⊗ₖ Q.effect g) * ρ).trace).re ≤
      avg univ (fun y : Y => avg univ (fun z : Z =>
        MixedBlock.prob ρ (M y) Q (fun b g => eval (Sum.elim z y) (p g) ≠ b))) := by
  classical
  have h := prediction_mass_bound p degree bad hbad (fun g y b => born ρ (M y) Q g b)
    (fun g y b => Comparison.re_trace_mul_nonneg ((M y).posSemidef b |>.kronecker
      (Q.posSemidef g)) hρ) _ (fun g y => born_sum_prediction ρ (M y) Q g)
  refine h.trans_eq ?_
  refine congrArg (avg (univ : Finset Y)) (funext fun y => ?_)
  have hf (g : G) (b : F) :
      born ρ (M y) Q g b * (1 - score (p g) y b) =
        avg univ (fun z : Z =>
          if eval (Sum.elim z y) (p g) ≠ b then born ρ (M y) Q g b else 0) := by
    unfold score
    have hsub : 1 - (avg univ fun z : Z => if eval (Sum.elim z y) (p g) = b then 1 else 0) =
        avg univ (fun z : Z => if eval (Sum.elim z y) (p g) ≠ b then 1 else 0) := by
      have he : (fun z : Z => (if eval (Sum.elim z y) (p g) = b then (1 : ℝ) else 0) +
          if eval (Sum.elim z y) (p g) ≠ b then 1 else 0) = fun _ => 1 := by
        funext z
        by_cases h : eval (Sum.elim z y) (p g) = b <;> simp [h]
      have hh := congrArg (avg (univ : Finset Z)) he
      rw [avg_add, avg_const univ_nonempty] at hh
      linarith
    rw [hsub, ← avg_scale]
    refine congrArg (avg (univ : Finset Z)) (funext fun z => ?_)
    split_ifs <;> simp
  change (∑ g, ∑ b, born ρ (M y) Q g b * (1 - score (p g) y b)) = _
  simp_rw [hf]
  simp only [avg, ← sum_div, MixedBlock.prob, born]
  congr 1
  simp_rw [Finset.sum_comm (s := (univ : Finset F)) (t := (univ : Finset Z))]
  rw [Finset.sum_comm (s := (univ : Finset G)) (t := (univ : Finset Z))]
  refine sum_congr rfl fun z _ => ?_
  rw [Finset.sum_comm (s := (univ : Finset G)) (t := (univ : Finset F))]
  exact sum_congr rfl fun b _ => sum_congr rfl fun g _ => by split_ifs <;> rfl

end Papers.LowTotalDegree.Tuple
