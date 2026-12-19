module

public import Papers.LowTotalDegree.TupleDimensionWitnessData
public import Papers.LowTotalDegree.TupleDimensionWitnessDistance
import Mathlib.Tactic

/-! The actual sampler has exactly two rejecting ordered type pairs,
both at the first axis. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple.DimensionWitness

open Finset DiagonalSampling Matrix MvPolynomial Cslib.Quantum EndToEnd StrategyMatrix
open scoped ComplexOrder

variable {F L A B : Type} [Field F] [Fintype F] [DecidableEq F]
  [Fintype L] [Nonempty L] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {m d : ℕ}

local notation "Pt" => (Fin (m + 1) → F)
local notation "Sym" => (Unit → F)
local notation "Density" => Matrix (Unit × Unit) (Unit × Unit) ℂ
local notation "P" => (player (F := F) L m d)
local notation "μ" => (1 - 1 / (Fintype.card F : ℝ))

private theorem map_deterministic (g : A → B) (a : A) :
    mapOutcome g (deterministic a) = deterministic (g a) := by
  apply POVM.ext
  intro b
  rw [mapOutcome_effect]
  by_cases hb : g a = b
  · subst b
    rw [sum_eq_single a]
    · simp [deterministic]
    · intro c _ hc
      simp [deterministic, hc]
    · simp
  · have h (c : A) (hc : c ∈ univ.filter fun x => g x = b) : c ≠ a := by
      rintro rfl
      exact hb (mem_filter.mp hc).2
    change _ = if b = g a then 1 else 0
    rw [ite_eq_right (Ne.symm hb)]
    exact sum_eq_zero fun c hc => by simp [deterministic, h c hc]

omit [Fintype L] [Nonempty L] in
private theorem deterministic_axis_eval (l : L) (j : Fin (m + 1)) (x : Pt) :
    axisEvalPOVM ((P).axis l) j x = deterministic
      (if j = 0 then (0 : Sym) else pointValue d x) := by
  unfold axisEvalPOVM
  simp only [player, map_deterministic, eval_axisReply_eq]

omit [Fintype F] [DecidableEq F] in
private theorem zero_pointValue_iff (d : ℕ) (x : Pt) :
    (0 : Sym) = pointValue d x ↔ x 0 = 0 := by
  constructor
  · intro h
    have hc : x 0 ^ (d + 1) = 0 := (congrFun h ()).symm
    by_contra hne
    exact pow_ne_zero _ hne hc
  · intro hx
    funext i
    simp [pointValue, hx]

private theorem zero_point_loss :
    avg univ (fun x : Pt => if (0 : Sym) ≠ pointValue d x then (1 : ℝ) else 0) = μ := by
  have he (x : Pt) : (0 : Sym) ≠ pointValue d x ↔ ¬x 0 = 0 :=
    not_congr (zero_pointValue_iff d x)
  simp_rw [he]
  rw [← avg_first_axis]
  change avg univ (fun _ : Fin m → F =>
    avg univ (fun t : F => if ¬t = 0 then (1 : ℝ) else 0)) = μ
  have hs : (univ.filter fun t : F => t = 0) = {0} := by ext t; simp
  simp_rw [false_fraction_complement, hs, card_singleton, Nat.cast_one]
  exact avg_const univ_nonempty _

private theorem axis_left_loss (j : Fin (m + 1)) :
    avg univ (fun l : L => avg univ (fun x : Pt =>
      MixedBlock.prob (1 : Density) (axisEvalPOVM ((P).axis l) j x) ((P).point x) (· ≠ ·))) =
      if j = 0 then μ else 0 := by
  classical
  simp_rw [deterministic_axis_eval, player, prob_deterministic]
  by_cases hj : j = 0
  · simp only [hj, ite_true, zero_point_loss, avg_const univ_nonempty]
  · simp [hj, avg_const univ_nonempty]

private theorem axis_right_loss (j : Fin (m + 1)) :
    avg univ (fun l : L => avg univ (fun x : Pt =>
      MixedBlock.prob (1 : Density) ((P).point x) (axisEvalPOVM ((P).axis l) j x) (· ≠ ·))) =
      if j = 0 then μ else 0 := by
  classical
  simp_rw [deterministic_axis_eval, player, prob_deterministic]
  by_cases hj : j = 0
  · have hn (x : Pt) : pointValue d x ≠ 0 ↔ (0 : Sym) ≠ pointValue d x := ne_comm
    simp only [hj, ite_true, hn, zero_point_loss, avg_const univ_nonempty]
  · simp [hj, avg_const univ_nonempty]

private theorem branch_loss (hD : d + 1 ≤ (m + 1) * d)
    (t : Fin (m + 1) × Fin 3 × Fin 3) :
    individualBranchReject (1 : Density) P P t =
      (if t = (0, 1, 0) then μ else 0) + (if t = (0, 0, 1) then μ else 0) := by
  classical
  obtain ⟨j, a, b⟩ := t
  fin_cases a <;> fin_cases b
  · simp [individualBranchReject, player, prob_deterministic, avg_const univ_nonempty]
  · simpa [individualBranchReject] using axis_right_loss (F := F) (L := L) (d := d) j
  · simp [individualBranchReject, player, prob_deterministic, eval_diagonalReply_eq hD,
      avg_const univ_nonempty]
  · simpa [individualBranchReject] using axis_left_loss (F := F) (L := L) (d := d) j
  · simp [individualBranchReject, player, prob_deterministic, avg_const univ_nonempty]
  · simp [individualBranchReject]
  · simp [individualBranchReject, individualDiagonalReject, player, prob_deterministic,
      eval_diagonalReply_eq hD, avg_const univ_nonempty]
  · simp [individualBranchReject]
  · simp [individualBranchReject, player, prob_deterministic, avg_const univ_nonempty]

/-- Exact sampled rejection: only axis–point and point–axis at axis zero,
each with its original probability `1/(9m)). -/
theorem exact_rejection (hm : 1 ≤ m) (hd : 1 ≤ d) :
    individualVerifierReject (1 : Density) P P =
      2 * μ / (9 * (m + 1 : ℕ)) := by
  have hmd : d ≤ m * d := by simpa using Nat.mul_le_mul_right d hm
  have hD : d + 1 ≤ (m + 1) * d := by rw [Nat.add_mul, one_mul]; omega
  simp only [individualVerifierReject, branch_loss hD, sum_add_distrib, sum_ite_eq', mem_univ,
    ite_true]
  ring

omit [Fintype F] [DecidableEq F] in
private theorem sym_ne_iff (x : Pt) (a : Sym) : a ≠ pointValue d x ↔ a () ≠ x 0 ^ (d + 1) := by
  constructor
  · intro h he
    apply h
    funext i
    cases i
    exact he
  · intro h he
    exact h (congrFun he ())

/-- Necessity-of-dimension example of the simultaneous individual-degree
corollary. The witness uses precisely its native test, a one-dimensional
product state, and one component. The dimension is denoted `m+1` in Lean. -/
theorem necessity_of_dimension (hm : 1 ≤ m) (hd : 1 ≤ d)
    (hq : 2 * ((m + 1) * d) + 1 ≤ Fintype.card F) :
    (1 : Density).PosSemidef ∧ (1 : Density).trace = 1 ∧
    (∀ x, IsProjPOVM ((P).point x)) ∧
    (∀ l j y, IsProjPOVM ((P).axis l j y)) ∧
    (∀ l j v b, IsProjPOVM ((P).diagonal l j v b)) ∧
    individualVerifierReject (1 : Density) P P = 2 * μ / (9 * (m + 1 : ℕ)) ∧
    ∀ w : Pt → Sym, IndividualTuple (d := d) (show (m + 1) * d < Fintype.card F by omega) w →
      1 - (d + 1 : ℕ) / (Fintype.card F : ℝ) ≤
        avg univ (fun x : Pt => if w x ≠ pointValue d x then (1 : ℝ) else 0) := by
  refine ⟨Matrix.PosSemidef.one, state_trace, fun x => deterministic_proj _, fun l j y =>
    deterministic_proj _, fun l j v b => deterministic_proj _, exact_rejection hm hd, ?_⟩
  intro w hw
  obtain ⟨p, hp, he⟩ := (individualTuple_iff_polynomials _ w).mp hw ()
  simp_rw [sym_ne_iff, he]
  exact point_distance_lower p (hp 0)

end Papers.LowTotalDegree.Tuple.DimensionWitness
