module

public import Papers.LowTotalDegree.TupleIndividualVerifier
import Mathlib.Tactic

/-! The supported word alphabet is precisely the evaluation code of
individual-degree-bounded polynomial tuples, not an extra restriction. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset MvPolynomial EndToEnd

variable {F I : Type} [Field F] {m d : ℕ}

theorem individualDegree_totalDegree (p : MvPolynomial (Fin (m + 1)) F)
    (h : ∀ j, p.degreeOf j ≤ d) : p.totalDegree ≤ (m + 1) * d := by
  classical
  unfold totalDegree
  refine Finset.sup_le fun t ht => ?_
  calc
    t.sum (fun _ k => k) = ∑ j, t j :=
      Finsupp.sum_fintype _ _ (fun _ => rfl)
    _ ≤ ∑ _j : Fin (m + 1), d :=
      Finset.sum_le_sum fun j _ => (le_degreeOf_of_mem_support j ht).trans (h j)
    _ = _ := by simp

variable [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I]

/-- The support clause in the final verifier theorem has exactly the intended
meaning in terms of actual polynomial labels. -/
theorem individualTuple_iff_polynomials (hq : (m + 1) * d < Fintype.card F)
    (w : (Fin (m + 1) → F) → I → F) :
    IndividualTuple (d := d) hq w ↔
      ∀ i, ∃ p : MvPolynomial (Fin (m + 1)) F, (∀ j, p.degreeOf j ≤ d) ∧
        ∀ x, w x i = eval x p := by
  constructor
  · intro hw i
    exact ⟨axisTupleLabel hq w i, hw.2 i, fun x => (axisTupleLabel_eval hq w hw.1 i x).symm⟩
  · intro h
    choose p hdeg he using h
    have hw : w ∈ tupleCode F I (m + 1) ((m + 1) * d) := by
      rw [mem_tupleCode]
      intro i
      simp only [EndToEnd.code, mem_filter, mem_univ, true_and]
      exact ⟨p i, individualDegree_totalDegree _ (hdeg i), he i⟩
    refine ⟨hw, fun i j => ?_⟩
    have hh := RevisedTensor.code_label_unique hq ⟨_, (mem_tupleCode w).mp hw i⟩
    have heq : axisTupleLabel hq w i = p i := hh.unique
      ⟨axisTupleLabel_degree hq w i, fun x => (axisTupleLabel_eval hq w hw i x).symm⟩
      ⟨individualDegree_totalDegree _ (hdeg i), he i⟩
    rw [heq]
    exact hdeg i j

end Papers.LowTotalDegree.Tuple
