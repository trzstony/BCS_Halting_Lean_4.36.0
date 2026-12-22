import NativeNestedHonestTable
import NativeLegalCoordinates
import NativeHonestDualCatalogue

/-! Honest coordinates for the odd-numbered short-view questions. The
same computed basis is used by the comparison columns. Every decoding
reads the actual ordered slots on the honest dense assignments. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
namespace HaltingLCS.NativeShortHonestCatalogue

open Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeLegalViewPackets
open HaltingLCS.NativeBinarySelection (eRows)
open HaltingLCS.NativeCoefficientRows (Row)
open HaltingLCS.NativeNestedHonestTable (gather gather_polytime)
open HaltingLCS.NativeHonestDualCatalogue (Question encQuestion)

abbrev Prepared := View × List Row
def encPrepared : Prepared ↪ List Bool := encPair encView eRows

def answers (p : Prepared) : List Row :=
  p.2.map fun bits => NativeLegalCoordinates.coordinates
    (p.1.2.2.2.1,gather (bits,p.1.2.2.1))

theorem answers_polytime : ComputableInPolyTime answers encPrepared eRows := by
  let x := fst encPrepared encBits
  let bits := snd encPrepared encBits
  have h := gather_polytime.comp (bits.prod x.fst'.snd'.snd'.fst')
  have hr : ComputableInPolyTime
      (fun p : Prepared × Row => NativeLegalCoordinates.coordinates
        (p.1.1.2.2.2.1,gather (p.2,p.1.1.2.2.1)))
      (encPair encPrepared encBits) encBits :=
    NativeLegalCoordinates.coordinates_polytime.comp (x.fst'.snd'.snd'.snd'.fst'.prod h)
  exact mapWithInput (f := fun p bits => NativeLegalCoordinates.coordinates
    (p.1.2.2.2.1,gather (bits,p.1.2.2.1))) (snd encView eRows) hr

def fromPrepared (p : Prepared) : Question :=
  (p.1.1,p.1.2.2.2.1.length,false,2*p.1.2.1+1,answers p)

theorem fromPrepared_polytime : ComputableInPolyTime fromPrepared encPrepared encQuestion := by
  have h := fst encView eRows
  have hn := (length_list encBits).comp h.snd'.snd'.snd'.fst'
  have hq := binary_add' (binary_mul' (const 2) h.snd'.fst') (const 1)
  exact h.fst'.prod (hn.prod ((const false).prod (hq.prod answers_polytime)))

def question (p : CoefficientView × List Row) : Question :=
  fromPrepared (computeView p.1,p.2)

theorem question_polytime :
    ComputableInPolyTime question (encPair encCoefficientView eRows) encQuestion :=
  fromPrepared_polytime.comp
    ((computeView_polytime.comp (fst encCoefficientView eRows)).prod (snd encCoefficientView eRows))

def questions (p : List CoefficientView × List Row) : List Question :=
  p.1.map (fun v => question (v,p.2))

theorem questions_polytime :
    ComputableInPolyTime questions (encPair (encList encCoefficientView) eRows)
      (encList encQuestion) := by
  let e := encPair (encList encCoefficientView) eRows
  have x := fst e encCoefficientView
  have hs := (snd (encList encCoefficientView) eRows).comp x
  exact mapWithInput (f := fun p v => question (v,p.2)) (fst (encList encCoefficientView) eRows)
    (question_polytime.comp ((snd e encCoefficientView).prod hs))

theorem question_id (p : CoefficientView × List Row) :
    (question p).2.2.2.1 = 2*p.1.2.1+1 := rfl

theorem question_at (p : CoefficientView × List Row) (i : Fin p.2.length) :
    ((question p).2.2.2.2)[i.val]'(by simp [question,fromPrepared,answers,i.isLt]) =
      NativeLegalCoordinates.coordinates
        ((computeView p.1).2.2.2.1,gather (p.2.get i,p.1.2.2.1)) := by
  simp [question,fromPrepared,answers,computeView]

end HaltingLCS.NativeShortHonestCatalogue

#print axioms HaltingLCS.NativeShortHonestCatalogue.questions_polytime
#print axioms HaltingLCS.NativeShortHonestCatalogue.question_at
