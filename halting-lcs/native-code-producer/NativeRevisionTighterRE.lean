import NativeRevisionTighterRuntime
import NativeRevisionProgramSyntax
import NativeBitWireREComplete

/-! Recognizable binary languages, exact syntax of halting pairs, malformed
strings, and fixed-count uniformity. These statements are parameterized
by the exact compiler's correctness so they can also be applied to the
new quadratic constructor once its gap and fidelity are established. -/
set_option maxHeartbeats 800000
namespace HaltingLCS.NativeRevisionTighterRE

open Turing.MultiTapeTM ComputableInPolyTime
open NativeActualRootPackets (RawInput encRaw)
open NativeHaltingLCSSpecification NativeRevisionTighterRuntime
open NativeRevisionProgramSyntax NativeTableInterpreterCodec
open NativeGridFeasibility.LiteralWire (binary_unpack_rec)
open NativeRowSyntax (FinalWord)
open Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition

noncomputable section

/-- For any recognizable binary language, its reducer has a single
fixed recognizer code and the sentinel encoding of the original input. -/
theorem binary_reduction_of_correct (f : RawInput → List FinalWord) (h : Correct9134 f)
    (P : List Bool → Prop) (hP : REPred P) :
    ∃ r : List Bool → RawInput, ComputableInPolyTime r encBits encRaw ∧
      (∀ x, halts (r x) ↔ P x) ∧
      ComputableInPolyTime (f ∘ r) encBits (encList NativeRowEmitter.finalEncoding) ∧
      ∀ x,
        (∀ row ∈ f (r x), NativeFinalListGame.ValidEncodedRow row) ∧
        ∃ N : Nonempty (Fin (Decoded (f (r x))).length), let _ := N
        (P x → ∃ d, 0 < d ∧ Nonempty (Positive.LiteralSolution (Decoded (f (r x))) d)) ∧
        (¬ P x → entangledValue (NativeFinalListGame.game (Decoded (f (r x)))) ≤ (9134/10000 : ℝ)) := by
  have hQ : REPred (fun n => P (unpack n)) := Partrec.comp hP binary_unpack_rec.to_comp
  obtain ⟨r,hr,hsem⟩ := re_halts_poly hQ
  refine ⟨r ∘ pack,hr.comp pack_polytime,?_,h.1.comp (hr.comp pack_polytime),?_⟩
  · intro x
    simpa only [Function.comp_apply,unpack_pack] using hsem (pack x)
  · intro x
    obtain ⟨hv,N,hy,hn⟩ := h.2 (r (pack x))
    have hs : halts (r (pack x)) ↔ P x := by
      simpa only [unpack_pack] using hsem (pack x)
    exact ⟨hv,N,fun hp => hy (hs.mpr hp),fun hp => hn (fun hh => hp (hs.mp hh))⟩

end
end HaltingLCS.NativeRevisionTighterRE

#print axioms HaltingLCS.NativeRevisionTighterRE.binary_reduction_of_correct
