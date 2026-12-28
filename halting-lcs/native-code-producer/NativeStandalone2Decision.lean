import NativeRevisionQuadraticDecision

/-! The exact standalone2 0.9135 promise, with both yes-cases. Hardness
uses the actual new quadratic outputs; membership handles every valid
explicit list, including the interval between 0.9134 and 0.9135. -/
set_option autoImplicit false
namespace HaltingLCS.NativeGridFeasibility.LiteralWire
open Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition
open NativeRowSyntax NativeFinalListGame
open Turing.MultiTapeTM ComputableInPolyTime

theorem standalone2_binary_wire_re_complete :
    (∃ recognize : List Bool → Prop, REPred recognize ∧
      ∀ (L : List FinalWord) (hL : 0 < (rows L).length), DistinctRows (rows L) →
        ((∃ S : Strategy (numericGame (rows L) hL), S.winProbability = 1) → recognize (wireEncoding L)) ∧
        ((∃ d, 0 < d ∧ Nonempty (NumericOperatorSolution (rows L) d)) → recognize (wireEncoding L)) ∧
        (entangledValue (numericGame (rows L) hL) ≤ (9135/10000 : ℝ) → ¬ recognize (wireEncoding L))) ∧
    ∀ (P : List Bool → Prop), REPred P →
      ∃ emit : List Bool → List FinalWord,
        ComputableInPolyTime emit encBits wireEncoding ∧
        ∀ x, DistinctRows (rows (emit x)) ∧ ∃ h : 0 < (rows (emit x)).length,
          (P x → ∃ d, 0 < d ∧ Nonempty (NumericOperatorSolution (rows (emit x)) d)) ∧
          (P x → ∃ T : Strategy (numericGame (rows (emit x)) h), T.winProbability = 1) ∧
          (¬ P x → entangledValue (numericGame (rows (emit x)) h) ≤ (9135/10000 : ℝ)) := by
  constructor
  · refine ⟨binaryAccepts,binaryAccepts_re,?_⟩
    intro L hL hw
    refine ⟨?_,?_,?_⟩
    · rintro ⟨S,hS⟩
      exact (binaryAccepts_on_wire L).mpr (wireAccepts_perfect L hL S hS)
    · rintro ⟨d,hd,⟨S⟩⟩
      exact (binaryAccepts_on_wire L).mpr (wireAccepts_operator L hL hw hd S)
    · exact fun h hB => wireRejects_gap L hL h ((binaryAccepts_on_wire L).mp hB)
  · intro P hP
    obtain ⟨f,hf,H⟩ := quadratic_binary_wire_re_complete_poly.2 P hP
    refine ⟨f,hf,fun x => ?_⟩
    obtain ⟨hv,hn,hy,hp,hgap⟩ := H x
    exact ⟨hv,hn,hy,hp,fun h => (hgap h).trans (by norm_num)⟩

end HaltingLCS.NativeGridFeasibility.LiteralWire
#print axioms HaltingLCS.NativeGridFeasibility.LiteralWire.standalone2_binary_wire_re_complete
