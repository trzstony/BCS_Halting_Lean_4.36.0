module

public import Papers.LowTotalDegree.TupleAxisSplit
public import Papers.LowTotalDegree.TupleVerifierMass
import Mathlib.Tactic

/-! Born-mass charging on an actual split axis. The legal polynomial answer
may be arbitrarily correlated with the decoded word conditional on the line,
but neither measurement observes the hidden point on that line. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset DiagonalSampling MvPolynomial Matrix Cslib.Quantum
open BCSHalting.RecoveryDistance (pair_mass_nonneg)
open scoped ComplexOrder Kronecker

variable {F G A ι κ : Type} [Field F] [Fintype F] [Fintype G] [Fintype A] [Nonempty A]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {h m d D : ℕ}

local notation "Y" => (Fin m → F)
local notation "Z" => (Fin 1 → F)
local notation "Poly" => MvPolynomial (Fin h) F
local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ

private theorem avg_sum_axis {I J : Type} [Fintype I] (S : Finset J) (f : I → J → ℝ) :
    avg univ (fun i => ∑ j ∈ S, f i j) = ∑ j ∈ S, avg univ (fun i => f i j) := by
  simp only [avg, ← Finset.sum_div]
  congr 1
  exact Finset.sum_comm

/-- The same-state bad mass for one actual offending coordinate, before
aggregating different chosen coordinates across the word outcomes. -/
theorem actual_bad_axis_mass {ρ : Density} (hρ : ρ.PosSemidef)
    (e : Fin 1 ⊕ Fin m ≃ Fin h) (M : Y → POVM A ι) (Q : POVM G κ)
    (p : G → Poly) (degree : ∀ g, (p g).totalDegree ≤ D)
    (axisAnswer : G → Y → A → MvPolynomial (Fin 1) F)
    (hlegal : ∀ g y a, (axisAnswer g y a).totalDegree ≤ d)
    (bad : Finset G) (hbad : ∀ g ∈ bad, d < (p g).degreeOf (e (Sum.inl 0))) :
    (1 - (D : ℝ) / Fintype.card F) *
      ∑ g ∈ bad, (((1 ⊗ₖ Q.effect g) * ρ).trace).re ≤
      avg univ (fun x : Fin h → F =>
        MixedBlock.prob ρ (M (x ∘ e ∘ Sum.inr)) Q (fun a g =>
          g ∈ bad ∧ eval x (p g) ≠
            eval (x ∘ e ∘ Sum.inl) (axisAnswer g (x ∘ e ∘ Sum.inr) a))) := by
  classical
  let μ (g : G) (y : Y) (a : A) := (((M y).effect a ⊗ₖ Q.effect g) * ρ).trace.re
  let w (g : G) := (((1 : Matrix ι ι ℂ) ⊗ₖ Q.effect g) * ρ).trace.re
  let score (g : G) (y : Y) (a : A) := avg univ (fun z : Z =>
    if eval (addressPointEquiv e (y, z)) (p g) = eval z (axisAnswer g y a) then (1 : ℝ) else 0)
  have hμ (g : G) (y : Y) (a : A) : 0 ≤ μ g y a := pair_mass_nonneg hρ _ _ a g
  have hw (g : G) (y : Y) : ∑ a, μ g y a = w g := by
    have hk : ∑ a, (M y).effect a ⊗ₖ Q.effect g = (∑ a, (M y).effect a) ⊗ₖ Q.effect g := by
      ext ⟨i, j⟩ ⟨k, l⟩
      simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul]
    simp only [μ, w, ← Complex.re_sum, ← trace_sum, ← Matrix.sum_mul, hk, (M y).sum_effect]
  have h0 (g : G) : 0 ≤ w g := by
    rw [← hw g 0]
    exact sum_nonneg fun a _ => hμ g 0 a
  have hBest (g : G) (hg : g ∈ bad) :
      (1 - (D : ℝ) / Fintype.card F) * w g ≤
        avg univ (fun y : Y => ∑ a, μ g y a * (1 - score g y a)) := by
    have hmax (y : Y) : ∃ a : A, ∀ a' : A, score g y a' ≤ score g y a := by
      obtain ⟨a, _, ha⟩ := exists_max_image univ (score g y) univ_nonempty
      exact ⟨a, fun a' => ha a' (mem_univ _)⟩
    choose best hb using hmax
    have hRoot := hidden_axis_prediction_actual (splitAddressPoly e (p g))
      ((splitAddress_degree e _).trans_le (degree g))
      (axis_split_leading_degree e _ (hbad g hg)) (fun y => axisAnswer g y (best y))
      (fun y => hlegal g y (best y))
    have hscore : avg univ (fun y => score g y (best y)) ≤ (D : ℝ) / Fintype.card F := by
      simpa only [score, addressPoint_eval] using hRoot
    have hh (y : Y) : w g * (1 - score g y (best y)) ≤ ∑ a, μ g y a * (1 - score g y a) := by
      rw [← hw g y, sum_mul]
      exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (sub_le_sub_left (hb y a) 1) (hμ g y a)
    have havg := avg_mono univ fun y (_ : y ∈ (univ : Finset Y)) => hh y
    have he : avg univ (fun y => 1 - score g y (best y)) =
        1 - avg univ (fun y => score g y (best y)) := by
      calc
        _ = avg (univ : Finset Y) (fun _ => 1) - avg univ (fun y => score g y (best y)) := by
          simp only [avg, sum_sub_distrib, sub_div]
        _ = _ := by rw [avg_const univ_nonempty]
    rw [avg_scale, he] at havg
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hscore 1) (h0 g)).trans havg
  rw [← addressPoint_average e, mul_sum]
  refine (sum_le_sum (fun g hg => hBest g hg)).trans_eq ?_
  have hHidden (g : G) (y : Y) (a : A) :
      μ g y a * (1 - score g y a) = avg univ (fun z : Z =>
        if eval (addressPointEquiv e (y, z)) (p g) ≠ eval z (axisAnswer g y a)
        then μ g y a
        else 0) := by
    have he : (fun z : Z =>
      (if eval (addressPointEquiv e (y, z)) (p g) = eval z (axisAnswer g y a) then 1 else 0) +
      (if eval (addressPointEquiv e (y, z)) (p g) ≠ eval z (axisAnswer g y a) then 1 else 0)) =
        (fun _ => (1 : ℝ)) := by
      funext z
      by_cases hz : eval (addressPointEquiv e (y, z)) (p g) = eval z (axisAnswer g y a)
      <;> simp [hz]
    have hh := congrArg (avg (univ : Finset Z)) he
    rw [avg_add, avg_const univ_nonempty] at hh
    change score g y a + _ = _ at hh
    have hr : 1 - score g y a = avg univ (fun z : Z =>
      if eval (addressPointEquiv e (y, z)) (p g) ≠ eval z (axisAnswer g y a) then 1 else 0) := by
      linarith
    rw [hr, ← avg_scale]
    refine congrArg (avg (univ : Finset Z)) (funext fun z => ?_)
    split_ifs <;> simp
  simp_rw [hHidden]
  rw [← avg_sum_axis bad]
  refine congrArg (avg (univ : Finset Y)) (funext fun y => ?_)
  simp_rw [← avg_sum_axis (univ : Finset A)]
  rw [← avg_sum_axis bad]
  refine congrArg (avg (univ : Finset Z)) (funext fun z => ?_)
  rw [Finset.sum_comm (s := bad)]
  have he : (addressPointEquiv e (y, z)) ∘ e ∘ Sum.inl = z := by
    funext j
    exact congrArg (Sum.elim z y) (e.symm_apply_apply (Sum.inl j))
  rw [addressPoint_visible, he]
  unfold MixedBlock.prob
  refine sum_congr rfl fun a _ => ?_
  have hf : univ.filter (fun g : G => g ∈ bad) = bad := by ext g; simp
  conv_lhs => rw [← hf, sum_filter]
  refine sum_congr rfl fun g _ => ?_
  by_cases hg : g ∈ bad <;> simp [hg, μ]

end Papers.LowTotalDegree.Tuple
