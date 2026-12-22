import NativeFinitePresentationAlphabet
import NativeRuntimePresentationPositive

/-! The encoded finite generator inventory is computed in polynomial
time. Repeated spellings in the inventory present the same finite set;
no relator occurrences are deduplicated. -/
set_option autoImplicit false
set_option maxHeartbeats 170000
namespace HaltingLCS.NativeFinitePresentationAlphabet

open Turing.MultiTapeTM ComputableInPolyTime
open NativeCodeWeightedJoin (Word Rows WeightedRow encWord encRows encRow encOutput)

variable {A : Type}

theorem supportNames_polytime (e : A ↪ List Bool) :
    ComputableInPolyTime (supportNames (A := A)) (encOutput e) (encList e) := by
  have wordNames : ComputableInPolyTime (List.map (Prod.fst : A × Bool → A))
      (encWord e) (encList e) := map (fst e encBool)
  have rowNames : ComputableInPolyTime (fun r : WeightedRow A => r.1.map Prod.fst)
      (encRow e) (encList e) := wordNames.comp (fst (encWord e) (encPair encNat encNat))
  have relNames : ComputableInPolyTime (fun l : Rows A => l.flatMap (fun r => r.1.map Prod.fst))
      (encRows e) (encList e) :=
    flatMapWithInput id' (rowNames.comp (snd (encRows e) (encRow e)))
  exact listAppend' (wordNames.comp (snd (encRows e) (encWord e)))
    (relNames.comp (fst (encRows e) (encWord e)))

end HaltingLCS.NativeFinitePresentationAlphabet

namespace HaltingLCS.NativeHaltingLCSSpecification

open Turing.MultiTapeTM ComputableInPolyTime
open NativeActualRootPackets (encRaw)
open NativeCodeScopedTags (encName)
open NativeFinitePresentationAlphabet (supportNames supportNames_polytime)

variable {nq ns : ℕ}
variable {eq : BinaryPairedPrefix.States ≃ Fin nq}
variable {es : BinaryUniversalPrefix.Tape ≃ Fin ns}

theorem presentation_with_inventory_polytime :
    ComputableInPolyTime (fun p => (supportNames (outputData eq es p), outputData eq es p))
      encRaw (encPair (encList encName) NativeCodeJoinedEmitter.encOutput) :=
  ((supportNames_polytime encName).comp weighted_output_polytime).prod weighted_output_polytime

end HaltingLCS.NativeHaltingLCSSpecification

#print axioms HaltingLCS.NativeHaltingLCSSpecification.presentation_with_inventory_polytime
