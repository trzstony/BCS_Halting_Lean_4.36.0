import NativeNumericPromiseHardness
import NativeIndexedDataSemidecision

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace HaltingLCS.NativeGridFeasibility.LiteralWire
open IndexedData
open Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition
open NativeHaltingLCSSpecification NativeRowSyntax NativeFinalListGame
open Turing.MultiTapeTM ComputableInPolyTime

noncomputable section

/-- The input language consists of all literal lists of distinct-variable
wire rows. Their interpretation assigns a natural name to each wire token
by an injective encoding. This renaming is only internal to the semidecider;
the polynomial reduction outputs the unchanged binary word list. -/
def wireAccepts (L : List FinalWord) : Prop := indexedAccepts (rows L)

theorem wireAccepts_re : REPred wireAccepts :=
  Partrec.comp indexedAccepts_re rows_rec.to_comp

theorem wireAccepts_characterization (L : List FinalWord) (hL : 0 < (rows L).length) :
    wireAccepts L ↔ (19 : ℝ) / 20 < entangledValue (numericGame (rows L) hL) := by
  unfold wireAccepts indexedAccepts
  rw [IndexedData.value_eq (rows L) hL]

theorem wireAccepts_perfect (L : List FinalWord) (hL : 0 < (rows L).length)
    (S : Strategy (numericGame (rows L) hL)) (hS : S.winProbability = 1) :
    wireAccepts L := by
  rw [wireAccepts_characterization L hL]
  have hv : S.winProbability ≤ entangledValue (numericGame (rows L) hL) :=
    le_csSup (winProbabilities_bddAbove _) ⟨S,rfl⟩
  linarith only [hS,hv]

theorem wireAccepts_operator (L : List FinalWord) (hL : 0 < (rows L).length)
    (hw : DistinctRows (rows L)) {d : ℕ} (hd : 0 < d) (S : NumericOperatorSolution (rows L) d) :
    wireAccepts L := by
  obtain ⟨T,hT⟩ := operator_numericPerfect S hL hw hd
  exact wireAccepts_perfect L hL T hT

theorem wireRejects_gap (L : List FinalWord) (hL : 0 < (rows L).length)
    (h : entangledValue (numericGame (rows L) hL) ≤ (9135/10000 : ℝ)) :
    ¬ wireAccepts L := by
  rw [wireAccepts_characterization L hL]
  linarith only [h]

/-- One and the same bit-polynomial reducer works for both positive
formulations on the raw wire; the noncomputable real game is interpreted
from that unchanged word list. -/
theorem wire_promise_reHard_poly {P : ℕ → Prop} (hP : REPred P) :
    ∃ emit : ℕ → List FinalWord,
      ComputableInPolyTime emit encNat (encList NativeRowEmitter.finalEncoding) ∧
      ∀ x, DistinctRows (rows (emit x)) ∧ ∃ h : 0 < (rows (emit x)).length,
        (P x → ∃ d, 0 < d ∧ Nonempty (NumericOperatorSolution (rows (emit x)) d)) ∧
        (P x → ∃ T : Strategy (numericGame (rows (emit x)) h), T.winProbability = 1) ∧
        (¬ P x → entangledValue (numericGame (rows (emit x)) h) ≤ (9135/10000 : ℝ)) := by
  obtain ⟨emit, hEmit, hOut⟩ := operator_promise_reHard_nat hP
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

/-- Corollary: the gap promise on explicitly listed systems is complete for
RE on the binary natural input convention, with polynomial-time many-one
hardness on the very same binary row representation recognized here. -/
theorem listed_wire_re_complete_poly :
    (∃ recognize : List FinalWord → Prop, REPred recognize ∧
      ∀ (L : List FinalWord) (hL : 0 < (rows L).length), DistinctRows (rows L) →
        ((∃ S : Strategy (numericGame (rows L) hL), S.winProbability = 1) → recognize L) ∧
        ((∃ d, 0 < d ∧ Nonempty (NumericOperatorSolution (rows L) d)) → recognize L) ∧
        (entangledValue (numericGame (rows L) hL) ≤ (9135/10000 : ℝ) → ¬ recognize L)) ∧
    ∀ (P : ℕ → Prop), REPred P →
      ∃ emit : ℕ → List FinalWord,
        ComputableInPolyTime emit encNat (encList NativeRowEmitter.finalEncoding) ∧
        ∀ x, DistinctRows (rows (emit x)) ∧ ∃ h : 0 < (rows (emit x)).length,
          (P x → ∃ d, 0 < d ∧ Nonempty (NumericOperatorSolution (rows (emit x)) d)) ∧
          (P x → ∃ T : Strategy (numericGame (rows (emit x)) h), T.winProbability = 1) ∧
          (¬ P x → entangledValue (numericGame (rows (emit x)) h) ≤ (9135/10000 : ℝ)) := by
  constructor
  · refine ⟨wireAccepts,wireAccepts_re,?_⟩
    intro L hp hw
    refine ⟨?_,?_,wireRejects_gap L hp⟩
    · rintro ⟨S,hS⟩
      exact wireAccepts_perfect L hp S hS
    · rintro ⟨d,hd,⟨S⟩⟩
      exact wireAccepts_operator L hp hw hd S
  · intro P hP
    exact wire_promise_reHard_poly hP

end
end HaltingLCS.NativeGridFeasibility.LiteralWire

#print axioms HaltingLCS.NativeGridFeasibility.LiteralWire.listed_wire_re_complete_poly
