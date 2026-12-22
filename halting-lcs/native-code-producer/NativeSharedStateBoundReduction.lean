import NativeHaltingDecisionCore
import NativeHaltingLCSComputability

/-! Logical reduction for the shared-state-size corollary. This module
does not implement the fixed-dimension feasibility decision procedure. -/
set_option autoImplicit false
namespace HaltingLCS.NativeHaltingLCSSpecification
open Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition
open NativeActualRootPackets (RawInput)
open NativeRowSyntax (FinalWord)
open Turing.MultiTapeTM

def BoundedSuccess (rows : List FinalWord) (D : ℕ) (a : ℝ) : Prop :=
  ∃ N : Nonempty (Fin (Decoded rows).length), let _ := N
    ∃ T : Strategy (NativeFinalListGame.game (Decoded rows)),
      Fintype.card T.Alice ≤ D ∧ Fintype.card T.Bob ≤ D ∧ a ≤ T.winProbability

def FinalBitLength (rows : List FinalWord) : ℕ :=
  (encList NativeRowEmitter.finalEncoding rows).length

theorem finalBitLength_computable : Computable FinalBitLength :=
  Primrec.list_length.to_comp.comp final_encoding_computable

theorem no_computable_bound_of_bounded_infeasible_re (a : ℝ) (ha : (9135/10000 : ℝ) < a)
    (hdec : REPred (fun x : List FinalWord × ℕ => ¬ BoundedSuccess x.1 x.2 a))
    (f : RawInput → List FinalWord) (hf : Correct f) :
    ¬ ∃ D : ℕ → ℕ, Computable D ∧ ∀ p, halts p →
      BoundedSuccess (f p) (D (FinalBitLength (f p))) a := by
  rintro ⟨D, hD, hpos⟩
  have hcomp := compiler_computable hf
  have hmap := hcomp.pair (hD.comp (finalBitLength_computable.comp hcomp))
  apply halts_not_computable
  apply ComputablePred.computable_iff_re_compl_re'.2
  refine ⟨halts_re, ?_⟩
  have hr : REPred (fun p => ¬ BoundedSuccess (f p) (D (FinalBitLength (f p))) a) :=
    Partrec.comp hdec hmap
  apply hr.of_eq
  intro p
  refine ⟨fun h hp => h (hpos p hp), ?_⟩
  intro hn
  rintro ⟨N, T, _, _, hwin⟩
  have he := (hf.2 p).2
  obtain ⟨N', _, hno⟩ := he
  have hle := le_csSup (winProbabilities_bddAbove (NativeFinalListGame.game (Decoded (f p))))
    (show T.winProbability ∈ Set.range Strategy.winProbability from ⟨T, rfl⟩)
  exact (not_le_of_gt ha) (hwin.trans (hle.trans (hno hn)))

end HaltingLCS.NativeHaltingLCSSpecification

#print axioms HaltingLCS.NativeHaltingLCSSpecification.no_computable_bound_of_bounded_infeasible_re
