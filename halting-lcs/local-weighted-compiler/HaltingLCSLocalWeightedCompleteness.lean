import HaltingLCSLocalWeightedLaw
import HaltingLCSLocalWeightedGlued

/-! Finite quotient witnesses glue to an attained perfect strategy for
the actual weighted local presentation. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 32

namespace HaltingLCS.LocalWeighted

open Papers.LowTotalDegree.BCSHalting Matrix QuantumParallelRepetition
open BaseGame BaseSpectral BaseSlofstraCompiler LocalWord
open HaltingGroupWitness (Word Letter)

noncomputable section

variable {I R Q : Type} [DecidableEq I]
variable (rels : R → Word I) (W : Word I)

variable [DecidableEq R] [Group Q] [Finite Q]



variable [Fintype I] [Fintype R]
variable (ν : R → ℚ) (hν : ∀ r, 0 < ν r) (hν₁ : ∑ r, ν r = 1)

theorem weighted_perfect {m : ℕ} (hm : 0 < m)
    (A : OperatorSolution (layout rels W) m) :
    ∃ T : Strategy (game rels W ν hν hν₁), T.winProbability = 1 := by
  apply PerfectIncidence.exists_perfect_of_transposed_rows hm (game rels W ν hν hν₁)
    A.rowPOVM A.variablePOVM
  intro x j a b hp hbad
  have hj := (questionWeight_pos_iff rels W ν hν hν₁ x j).1 hp
  by_cases ha : legal (layout rels W) x a
  · have hne : b ≠ a j := by
      intro e
      have ht : accept (layout rels W) x j a b = true :=
        decide_eq_true ⟨hj, ha, e.symm⟩
      exact Bool.noConfusion (ht.symm.trans hbad)
    apply PerfectIncidence.mul_eq_zero_of_eigenvalue_ne _ _ (A.reflection j) (sign_ne hne)
    · exact bitEffect_eigen_right _ (A.involutive j) b
    · exact A.row_eigen_active x hj a
  · change (A.variablePOVM j).effect b * (A.rowPOVM x).effect a = 0
    rw [A.illegal_zero x a ha, mul_zero]

theorem quotient_weighted_perfect (f : I → Q)
    (hRel : ∀ k, HaltingGroupWitness.value f (rels k) = 1)
    (hW : HaltingGroupWitness.value f W ≠ 1) :
    ∃ T : Strategy (game rels W ν hν hν₁), T.winProbability = 1 := by
  obtain ⟨n, hn, ⟨A⟩⟩ := quotient_operator_solution rels W f hRel hW
  exact weighted_perfect rels W ν hν hν₁ hn A

end

end HaltingLCS.LocalWeighted
