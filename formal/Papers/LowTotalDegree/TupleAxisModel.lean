module

public import Papers.LowTotalDegree.TupleAxisSplit
public import Papers.LowTotalDegree.TupleVerifierExtraction
import Mathlib.Tactic

/-! The individual-degree axis view: an axis sampler exposes every coordinate
other than the chosen one. Univariate answers can be represented by exactly
their legal coefficients, as with the diagonal line answers. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset DiagonalSampling MvPolynomial EndToEnd StrategyMatrix Cslib.Quantum

variable {F I : Type} [Field F] {m d D : ℕ}

/-- A fixed split with the unique hidden slot placed at the actual axis. -/
def axisSplitEquiv (j : Fin (m + 1)) : Fin 1 ⊕ Fin m ≃ Fin (m + 1) :=
  let e := (finSumFinEquiv (m := 1) (n := m)).trans (finCongr (Nat.add_comm 1 m))
  e.trans (Equiv.swap (e (Sum.inl 0)) j)

@[simp] theorem axisSplitEquiv_hidden (j : Fin (m + 1)) :
    axisSplitEquiv j (Sum.inl 0) = j := by
  simp [axisSplitEquiv]

/-- Direct conversion of a legal coefficient reply to a polynomial in the
one hidden field coordinate; no choice of a label is required. -/
noncomputable def axisPolynomial (c : Fin (d + 1) → F) : MvPolynomial (Fin 1) F :=
  ∑ j, C (c j) * X 0 ^ (j : ℕ)

theorem axisPolynomial_degree (c : Fin (d + 1) → F) : (axisPolynomial c).totalDegree ≤ d := by
  refine (totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le fun j _ => ?_
  have h := (totalDegree_mul (C (c j)) ((X (0 : Fin 1)) ^ (j : ℕ))).trans
    (add_le_add le_rfl (totalDegree_pow _ _))
  simp only [totalDegree_C, zero_add, totalDegree_X, mul_one] at h
  exact h.trans (Nat.le_of_lt_succ j.isLt)

theorem axisPolynomial_eval (c : Fin (d + 1) → F) (x : Fin 1 → F) :
    eval x (axisPolynomial c) = (polynomialFromWire c).eval (x 0) := by
  simp [axisPolynomial, polynomialFromWire, Polynomial.eval_finsetSum]

variable [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I]

local notation "Pt" => (Fin (m + 1) → F)
local notation "Sym" => (I → F)
local notation "Word" => (Pt → Sym)
local notation "Poly" => MvPolynomial (Fin (m + 1)) F

/-- Recover the unique polynomial for each component of a total-degree tuple. -/
noncomputable def axisTupleLabel (hq : D < Fintype.card F) (w : Word) (i : I) : Poly := by
  classical
  exact if hw : w ∈ tupleCode F I (m + 1) D then
    (RevisedTensor.code_label_unique hq ⟨_, (mem_tupleCode w).mp hw i⟩).exists.choose
  else 0

theorem axisTupleLabel_degree (hq : D < Fintype.card F) (w : Word) (i : I) :
    (axisTupleLabel hq w i).totalDegree ≤ D := by
  classical
  by_cases h : w ∈ tupleCode F I (m + 1) D
  · simp only [axisTupleLabel, dite_eq_left h]
    exact (RevisedTensor.code_label_unique hq ⟨_, (mem_tupleCode w).mp h i⟩).exists.choose_spec.1
  · simp [axisTupleLabel, h]

theorem axisTupleLabel_eval (hq : D < Fintype.card F) (w : Word)
    (hw : w ∈ tupleCode F I (m + 1) D) (i : I) (x : Pt) :
    eval x (axisTupleLabel hq w i) = w x i := by
  classical
  rw [axisTupleLabel, dite_eq_left hw]
  have he := (RevisedTensor.code_label_unique hq
    ⟨_, (mem_tupleCode w).mp hw i⟩).exists.choose_spec.2 x
  exact he.symm

end Papers.LowTotalDegree.Tuple
