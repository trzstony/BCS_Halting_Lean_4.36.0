module

public import Papers.LowTotalDegree.BCSHalting.BaseSpectral
import Mathlib.Tactic

/-! Attained completeness of the base game in the manuscript's compiler.
The padded answer is a total function, with false entries outside the row.
The verifier samples one uniform row and one uniform variable within it. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.BaseGame

open Finset Matrix QuantumParallelRepetition BaseSpectral
open scoped BigOperators ComplexOrder

variable {X V : Type}

/-- The finite binary system, with an explicit nonempty support for each row. -/
structure Layout (X V : Type) where
  support : X → Finset V
  rhs : X → Bool
  nonempty : ∀ x, (support x).Nonempty

def intSign (b : Bool) : ℤ := if b then -1 else 1

theorem intSign_cast (b : Bool) : (intSign b : ℂ) = sign b := by
  cases b <;> norm_num [intSign, sign]

variable [Fintype X] [Fintype V] [DecidableEq V]

/-- One fixed answer alphabet is used for all rows. Padding never alters an
on-row response, and there is one legal padding per satisfying row assignment. -/
def legal (D : Layout X V) (x : X) (a : V → Bool) : Prop :=
  (∀ j, j ∉ D.support x → a j = false) ∧
    (∏ j ∈ D.support x, intSign (a j)) = intSign (D.rhs x)

instance (D : Layout X V) (x : X) (a : V → Bool) : Decidable (legal D x a) :=
  inferInstanceAs (Decidable (_ ∧ (_ : ℤ) = _))

/-- This predicate compares Bob's bit with the variable named in the question. -/
def accept (D : Layout X V) (x : X) (j : V) (a : V → Bool) (b : Bool) : Bool :=
  decide (j ∈ D.support x ∧ legal D x a ∧ a j = b)

omit [Fintype X] in
theorem accept_projection (D : Layout X V) (x : X) (j : V) (a : V → Bool)
    (b c : Bool) (hb : accept D x j a b = true) (hc : accept D x j a c = true) :
    b = c :=
  (of_decide_eq_true hb).2.2.symm.trans (of_decide_eq_true hc).2.2

/-- Rational probability, independently executable on finite codes. -/
def mass (D : Layout X V) (x : X) (j : V) : ℚ :=
  if j ∈ D.support x then ((Fintype.card X : ℚ) * ((D.support x).card : ℚ))⁻¹ else 0

omit [Fintype V] in
theorem mass_real (D : Layout X V) (x : X) (j : V) :
    (mass D x j : ℝ) =
      if j ∈ D.support x then ((Fintype.card X : ℝ) * ((D.support x).card : ℝ))⁻¹ else 0 := by
  unfold mass
  split <;> simp

theorem mass_normalized [Nonempty X] (D : Layout X V) :
    ∑ x, ∑ j, (mass D x j : ℝ) = 1 := by
  have hX : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hs (x : X) : ((D.support x).card : ℝ) ≠ 0 := by
    exact_mod_cast Finset.card_ne_zero.mpr (D.nonempty x)
  have hx (x : X) : (∑ j, (mass D x j : ℝ)) = (Fintype.card X : ℝ)⁻¹ := by
    simp only [mass_real, ← Finset.sum_filter]
    rw [show (Finset.univ.filter fun j => j ∈ D.support x) = D.support x by
      ext j
      simp, Finset.sum_const, nsmul_eq_mul]
    field_simp [hX, hs x]
  simp only [hx, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hX]

noncomputable def game [Nonempty X] (D : Layout X V) :
    Game X V (V → Bool) Bool where
  questionWeight x j := (mass D x j : ℝ)
  weight_nonneg x j := by rw [mass_real]; split <;> positivity
  weight_normalized := mass_normalized D
  predicate := accept D

theorem incidence_of_weight_pos [Nonempty X] (D : Layout X V) {x : X} {j : V}
    (h : 0 < (game D).questionWeight x j) : j ∈ D.support x := by
  by_contra hn
  change 0 < (mass D x j : ℝ) at h
  simp [mass_real, hn] at h

omit [Fintype X] [Fintype V] [DecidableEq V] in
/-- The reflection presentation with the distinguished central involution already
specialized to -1. This is the operator solution in the compiler step. -/
structure OperatorSolution (D : Layout X V) (m : ℕ) where
  reflection : V → M m
  selfAdjoint : ∀ j, star (reflection j) = reflection j
  involutive : ∀ j, reflection j * reflection j = 1
  rowCommute : ∀ x j, j ∈ D.support x → ∀ k, k ∈ D.support x →
    Commute (reflection j) (reflection k)
  rowProduct : ∀ x, (D.support x).noncommProd reflection
    (fun j hj k hk _ => rowCommute x j hj k hk) = sign (D.rhs x) • 1

namespace OperatorSolution

variable {D : Layout X V} {m : ℕ} (S : OperatorSolution D m)

/-- Outside the measured row the reflection is the identity, so its bit is false. -/
def padded (x : X) (j : V) : M m :=
  if j ∈ D.support x then S.reflection j else 1

omit [Fintype X] [Fintype V] in
theorem padded_commute (x : X) (j k : V) : Commute (S.padded x j) (S.padded x k) := by
  unfold padded
  split <;> split
  · exact S.rowCommute x j ‹_› k ‹_›
  · exact Commute.one_right _
  · exact Commute.one_left _
  · exact Commute.refl _

omit [Fintype X] [Fintype V] in
theorem padded_star (x : X) (j : V) : star (S.padded x j) = S.padded x j := by
  unfold padded
  split
  · exact S.selfAdjoint j
  · exact star_one _

omit [Fintype X] [Fintype V] in
theorem padded_involutive (x : X) (j : V) :
    S.padded x j * S.padded x j = 1 := by
  unfold padded
  split
  · exact S.involutive j
  · exact one_mul _

noncomputable def rowPOVM (x : X) : POVM (V → Bool) (Fin m) :=
  jointPOVM (S.padded x) (S.padded_commute x) (S.padded_star x) (S.padded_involutive x)

noncomputable def variablePOVM (j : V) : POVM Bool (Fin m) :=
  bitPOVM (S.reflection j) (S.selfAdjoint j) (S.involutive j)

omit [Fintype X] in
theorem row_eigen (x : X) (j : V) (a : V → Bool) :
    S.padded x j * (S.rowPOVM x).effect a = sign (a j) • (S.rowPOVM x).effect a :=
  jointOn_eigen (S.padded x) (S.padded_commute x) _ _
    (S.padded_involutive x) (Finset.mem_univ j)

omit [Fintype X] in
theorem row_eigen_active (x : X) {j : V} (hj : j ∈ D.support x) (a : V → Bool) :
    S.reflection j * (S.rowPOVM x).effect a = sign (a j) • (S.rowPOVM x).effect a := by
  simpa only [padded, ite_eq_left hj] using S.row_eigen x j a

set_option backward.isDefEq.respectTransparency false in
omit [Fintype X] in
theorem row_eigen_product (x : X) (a : V → Bool) (s : Finset V) (hs : s ⊆ D.support x) :
    s.noncommProd S.reflection (fun j hj k hk _ => S.rowCommute x j (hs hj) k (hs hk)) *
      (S.rowPOVM x).effect a = (∏ j ∈ s, sign (a j)) • (S.rowPOVM x).effect a := by
  induction s using Finset.induction with
  | empty => simp only [Finset.noncommProd_empty, one_mul, Finset.prod_empty, one_smul]
  | @insert j s hj ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hj, Finset.prod_insert hj, mul_assoc,
      ih (fun _ hk => hs (Finset.mem_insert_of_mem hk)), Matrix.mul_smul,
      S.row_eigen_active x (hs (Finset.mem_insert_self _ _)), smul_smul, mul_comm]

private theorem scalar_smul_eq_zero {c d : ℂ} (hcd : c ≠ d) (P : M m)
    (h : c • P = d • P) : P = 0 :=
  (smul_eq_zero.mp (show (c - d) • P = 0 by rw [sub_smul, h, sub_self])).resolve_left
    (sub_ne_zero.mpr hcd)

omit [Fintype X] in
theorem illegal_zero (x : X) (a : V → Bool) (h : ¬ legal D x a) :
    (S.rowPOVM x).effect a = 0 := by
  by_cases hpad : ∀ j, j ∉ D.support x → a j = false
  · have hpar : (∏ j ∈ D.support x, intSign (a j)) ≠ intSign (D.rhs x) :=
      fun he => h ⟨hpad, he⟩
    have hprod := S.row_eigen_product x a (D.support x) (Subset.rfl)
    rw [S.rowProduct, smul_mul_assoc, one_mul] at hprod
    have hd : sign (D.rhs x) ≠ ∏ j ∈ D.support x, sign (a j) := by
      simp_rw [← intSign_cast, ← Int.cast_prod]
      exact_mod_cast hpar.symm
    exact scalar_smul_eq_zero hd _ hprod
  · push Not at hpad
    obtain ⟨j, hj, hbit⟩ := hpad
    have he := S.row_eigen x j a
    rw [padded, ite_eq_right hj, one_mul] at he
    apply scalar_smul_eq_zero (sign_ne (Ne.symm hbit))
    rw [show sign false = 1 by rfl, one_smul]
    exact he

include S in
/-- A finite-dimensional representation with (J=-I), expressed by its
reflections, yields an attained score of 1 for the directed base game. -/
theorem exists_perfect [Nonempty X] (hm : 0 < m) :
    ∃ T : Strategy (game D), T.winProbability = 1 := by
  apply PerfectIncidence.exists_perfect_of_transposed_rows hm (game D) S.rowPOVM S.variablePOVM
  intro x j a b hp hbad
  have hj := incidence_of_weight_pos D hp
  by_cases ha : legal D x a
  · have hne : b ≠ a j := by
      intro e
      have ht : accept D x j a b = true := decide_eq_true ⟨hj, ha, e.symm⟩
      exact Bool.noConfusion (ht.symm.trans hbad)
    apply PerfectIncidence.mul_eq_zero_of_eigenvalue_ne _ _ (S.reflection j) (sign_ne hne)
    · exact bitEffect_eigen_right _ (S.involutive j) b
    · exact S.row_eigen_active x hj a
  · change (S.variablePOVM j).effect b * (S.rowPOVM x).effect a = 0
    rw [S.illegal_zero x a ha, mul_zero]

end OperatorSolution
end Papers.LowTotalDegree.BCSHalting.BaseGame
