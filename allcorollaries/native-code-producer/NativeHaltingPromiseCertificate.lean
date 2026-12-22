import NativeSharedStateBoundReduction

set_option autoImplicit false
namespace HaltingLCS.NativeHaltingLCSSpecification
open NativeActualRootPackets (RawInput)
open NativeRowSyntax (FinalWord)
open Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition

/-- Only the promised gap needs to be recognized by a bounded-dimensional
infeasibility certificate. No behavior on invalid games or intermediate
thresholds is needed. -/
theorem no_computable_bound_of_gap_certificate (a : ℝ)
    (f : RawInput → List FinalWord) (hf : Correct f)
    {certificate : List FinalWord × ℕ → Prop} (hcert : REPred certificate)
    (hy : ∀ rows D, BoundedSuccess rows D a → ¬ certificate (rows,D))
    (hn : ∀ p D, ¬ halts p → certificate (f p,D)) :
    ¬ ∃ D : ℕ → ℕ, Computable D ∧ ∀ p, halts p →
      BoundedSuccess (f p) (D (FinalBitLength (f p))) a := by
  rintro ⟨D, hD, hp⟩
  have hcomp := compiler_computable hf
  have hmap := hcomp.pair (hD.comp (finalBitLength_computable.comp hcomp))
  apply halts_not_computable
  apply ComputablePred.computable_iff_re_compl_re'.2
  refine ⟨halts_re, ?_⟩
  have hre : REPred (fun p => certificate (f p,D (FinalBitLength (f p)))) :=
    Partrec.comp hcert hmap
  apply hre.of_eq
  intro p
  exact ⟨fun hc hh => hy _ _ (hp p hh) hc, hn p _⟩

end HaltingLCS.NativeHaltingLCSSpecification

#print axioms HaltingLCS.NativeHaltingLCSSpecification.no_computable_bound_of_gap_certificate
