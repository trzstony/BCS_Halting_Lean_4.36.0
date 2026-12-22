import NativeWireREComplete
import NativeTableInterpreterCodec
import NativeGenericWireRecognition

set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace HaltingLCS.NativeGridFeasibility.LiteralWire
open Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition
open NativeHaltingLCSSpecification NativeRowSyntax NativeTableInterpreterCodec
open Turing.MultiTapeTM ComputableInPolyTime
abbrev wireEncoding := encList NativeRowEmitter.finalEncoding

def binaryAccepts (w : List Bool) : Prop :=
  ∃ L : List FinalWord, wireEncoding L = w ∧ wireAccepts L

theorem binaryAccepts_re : REPred binaryAccepts :=
  HaltingLCS.GenericWire.rePred_image wireEncoding final_encoding_computable wireAccepts_re

theorem binaryAccepts_on_wire (L : List FinalWord) :
    binaryAccepts (wireEncoding L) ↔ wireAccepts L := by
  constructor
  · rintro ⟨M,hM,h⟩
    exact wireEncoding.injective hM ▸ h
  · exact fun h => ⟨L,rfl,h⟩

theorem binary_unpack_rec : Primrec unpack := by
  have h : Primrec Nat.bits := primrec_binaryNat.of_eq (fun n => encNat_apply n)
  exact Primrec.list_take.comp (Primrec.pred.comp (Primrec.list_length.comp h)) h

/-- Polynomial hardness for every RE language of finite bit strings:
the sentinel codec preserves leading zeros and the empty input. -/
theorem wire_promise_reHard_words {P : List Bool → Prop} (hP : REPred P) :
    ∃ emit : List Bool → List FinalWord,
      ComputableInPolyTime emit encBits (encList NativeRowEmitter.finalEncoding) ∧
      ∀ x, DistinctRows (rows (emit x)) ∧ ∃ h : 0 < (rows (emit x)).length,
        (P x → ∃ d, 0 < d ∧ Nonempty (NumericOperatorSolution (rows (emit x)) d)) ∧
        (P x → ∃ T : Strategy (numericGame (rows (emit x)) h), T.winProbability = 1) ∧
        (¬ P x → entangledValue (numericGame (rows (emit x)) h) ≤ (9135/10000 : ℝ)) := by
  have hQ : REPred (fun n => P (unpack n)) := Partrec.comp hP binary_unpack_rec.to_comp
  obtain ⟨f, hf, hs⟩ := wire_promise_reHard_poly hQ
  refine ⟨f ∘ pack, hf.comp pack_polytime, ?_⟩
  intro x
  simpa only [Function.comp_apply,unpack_pack] using hs (pack x)


/-- RE-completeness on framed bit-string instances, with the polynomial
hardness reduction from arbitrary RE bit-string languages producing exactly
that encoding. Both positive forms share the same RE separator. -/
theorem binary_wire_re_complete_poly :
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
    exact wire_promise_reHard_words hP

end HaltingLCS.NativeGridFeasibility.LiteralWire

#print axioms HaltingLCS.NativeGridFeasibility.LiteralWire.binary_wire_re_complete_poly
