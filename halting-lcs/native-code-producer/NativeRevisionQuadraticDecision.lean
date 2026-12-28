import NativeRevisionQuadraticFinal
import NativeBitWireREComplete

/-! Use the existing numeric recognition boundary with the new actual
0.9134 compiler. The emitted binary list is not renumbered by the reduction. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace HaltingLCS.NativeGridFeasibility.LiteralWire
open Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition
open NativeHaltingLCSSpecification NativeRowSyntax NativeTableInterpreterCodec
open NativeFinalListGame
open Turing.MultiTapeTM ComputableInPolyTime
noncomputable section

theorem quadratic_wire_promise_reHard_words {P : List Bool → Prop} (hP : REPred P) :
    ∃ emit : List Bool → List FinalWord,
      ComputableInPolyTime emit encBits (encList NativeRowEmitter.finalEncoding) ∧
      ∀ x, DistinctRows (rows (emit x)) ∧ ∃ h : 0 < (rows (emit x)).length,
        (P x → ∃ d, 0 < d ∧ Nonempty (NumericOperatorSolution (rows (emit x)) d)) ∧
        (P x → ∃ T : Strategy (numericGame (rows (emit x)) h), T.winProbability = 1) ∧
        (¬ P x → entangledValue (numericGame (rows (emit x)) h) ≤ (9134/10000 : ℝ)) := by
  obtain ⟨k₀,_,H⟩ := NativeRevisionQuadraticFinal.recognizable_words
  obtain ⟨emit,hEmit,hOut⟩ := H k₀ (le_refl _) P hP
  refine ⟨emit,hEmit,?_⟩
  intro x
  obtain ⟨hw,N,hyes,hno⟩ := hOut x
  let _ : Nonempty (Fin (Decoded (emit x)).length) := N
  have hD := distinctRows_of_valid (emit x) hw
  refine ⟨hD,numeric_nonempty (emit x),?_,?_,?_⟩
  · intro hx
    obtain ⟨d,hd,⟨S⟩⟩ := hyes hx
    exact ⟨d,hd,⟨numericOperator (emit x) hw S⟩⟩
  · intro hx
    obtain ⟨d,hd,⟨S⟩⟩ := hyes hx
    exact operator_numericPerfect (numericOperator (emit x) hw S) _ hD hd
  · intro hx
    have hn := hno hx
    let G := numericGame (rows (emit x)) (numeric_nonempty (emit x))
    by_cases hs : (Set.range (Strategy.winProbability (G := G))).Nonempty
    · change sSup _ ≤ _
      refine csSup_le hs ?_
      rintro _ ⟨T,rfl⟩
      let S := numericToOrig (emit x) hw T
      have hS := numericToOrig_win (emit x) hw T
      have hval : S.winProbability ≤ entangledValue (game (Decoded (emit x))) :=
        le_csSup (winProbabilities_bddAbove _) ⟨S,rfl⟩
      exact hS.symm.trans_le (hval.trans hn)
    · unfold entangledValue
      rw [Set.not_nonempty_iff_eq_empty.mp hs,Real.sSup_empty]
      norm_num

theorem quadratic_binary_wire_re_complete_poly :
    (∃ recognize : List Bool → Prop, REPred recognize ∧
      ∀ (L : List FinalWord) (hL : 0 < (rows L).length), DistinctRows (rows L) →
        ((∃ S : Strategy (numericGame (rows L) hL), S.winProbability = 1) → recognize (wireEncoding L)) ∧
        ((∃ d, 0 < d ∧ Nonempty (NumericOperatorSolution (rows L) d)) → recognize (wireEncoding L)) ∧
        (entangledValue (numericGame (rows L) hL) ≤ (9134/10000 : ℝ) → ¬ recognize (wireEncoding L))) ∧
    ∀ (P : List Bool → Prop), REPred P →
      ∃ emit : List Bool → List FinalWord,
        ComputableInPolyTime emit encBits wireEncoding ∧
        ∀ x, DistinctRows (rows (emit x)) ∧ ∃ h : 0 < (rows (emit x)).length,
          (P x → ∃ d, 0 < d ∧ Nonempty (NumericOperatorSolution (rows (emit x)) d)) ∧
          (P x → ∃ T : Strategy (numericGame (rows (emit x)) h), T.winProbability = 1) ∧
          (¬ P x → entangledValue (numericGame (rows (emit x)) h) ≤ (9134/10000 : ℝ)) := by
  constructor
  · refine ⟨binaryAccepts,binaryAccepts_re,?_⟩
    intro L hL hw
    refine ⟨?_,?_,?_⟩
    · rintro ⟨S,hS⟩
      exact (binaryAccepts_on_wire L).mpr (wireAccepts_perfect L hL S hS)
    · rintro ⟨d,hd,⟨S⟩⟩
      exact (binaryAccepts_on_wire L).mpr (wireAccepts_operator L hL hw hd S)
    · exact fun h hB => wireRejects_gap L hL (h.trans (by norm_num)) ((binaryAccepts_on_wire L).mp hB)
  · intro P hP
    exact quadratic_wire_promise_reHard_words hP

end
end HaltingLCS.NativeGridFeasibility.LiteralWire
#print axioms HaltingLCS.NativeGridFeasibility.LiteralWire.quadratic_binary_wire_re_complete_poly
