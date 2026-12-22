import NativeLegalLinearImage
import NativeCodeFourierTickets

/-! Fourier packet serialization of an ordered legal-test view whose
explicit coefficient constraints and slot readout are given by the
arithmetization. The legal answer basis is computed, not an input.
The producer keeps repeated Bob slots and their full probability. -/
set_option autoImplicit false
set_option maxHeartbeats 700000

namespace HaltingLCS.NativeLegalViewPackets

open Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeCodeFourierTickets
open HaltingLCS.NativeRootMassArithmetic (Fraction encFrac value)
open HaltingLCS.NativeBinarySelection (eRows)
open HaltingLCS.NativeCoefficientRows (Row)

abbrev View := ℕ × (ℕ × (List ℕ × (List Row × Fraction)))
abbrev ViewSlot := View × (ℕ × ℕ)
def encView : View ↪ List Bool :=
  encPair encUnary (encPair encNat (encPair (encList encNat) (encPair eRows encFrac)))
def encSlot : (ℕ × ℕ) ↪ List Bool := encPair encNat encUnary
def encViewSlot : ViewSlot ↪ List Bool := encPair encView encSlot

def leftCols (rows : List Row) (j : ℕ) : ColumnArray :=
  rows.map fun r => [r.getD j false]

theorem leftCols_polytime :
    ComputableInPolyTime (fun x : List Row × ℕ => leftCols x.1 x.2)
      (encPair eRows encUnary) encColumnArray := by
  let h := fst eRows encUnary
  let j := snd eRows encUnary
  let e := encPair eRows encUnary
  have hb := bitsGetDWithInput (snd e encBits) (j.comp (fst e encBits)) false
  have hx : ComputableInPolyTime (fun x : (List Row × ℕ) × Row => [x.2.getD x.1.2 false])
      (encPair e encBits) encBits :=
    listToBits.comp (hb.cons' (const []))
  exact mapWithInput h hx

def viewPacket (x : ViewSlot) : Packet :=
  let ⟨budget,a,bobs,basis,w⟩ := x.1
  let ⟨b,j⟩ := x.2
  ((a,b),(budget,1,basis.length,1),(leftCols basis j,[[true]]),
    (w.1,w.2 * (2 * bobs.length)))

theorem viewPacket_polytime : ComputableInPolyTime viewPacket encViewSlot encPacket := by
  have h : ComputableInPolyTime (id : ViewSlot → ViewSlot) encViewSlot encViewSlot := id'
  have hw := h.fst'.snd'.snd'.snd'.snd'
  have hl := (length_list encNat).comp h.fst'.snd'.snd'.fst'
  have hB := h.fst'.snd'.snd'.snd'.fst'
  exact (h.fst'.snd'.fst'.prod h.snd'.fst').prod
    ((h.fst'.fst'.prod ((const 1).prod (((length_list encBits).comp hB).prod (const 1)))).prod
      (((leftCols_polytime.comp (hB.prod h.snd'.snd')).prod (const [[true]])).prod
        (hw.fst'.prod (binary_mul' hw.snd' (binary_mul' (const 2) (unary_to_binary.comp hl))))))

def viewPackets (v : View) : List Packet :=
  v.2.2.1.zipIdx.map fun z => viewPacket (v,z)

theorem viewPackets_polytime : ComputableInPolyTime viewPackets encView (encList encPacket) := by
  have h : ComputableInPolyTime (id : View → View) encView encView := id'
  exact mapWithInput ((zipIdx encNat).comp h.snd'.snd'.fst') viewPacket_polytime

theorem viewPackets_length (v : View) : (viewPackets v).length = v.2.2.1.length := by
  simp [viewPackets]

theorem viewPacket_questions (x : ViewSlot) :
    (viewPacket x).1 = (x.1.2.1,x.2.1) := rfl

theorem leftCols_exact {m n : ℕ} (B : Fin m → Fin n → Bool) (j : Fin n) :
    leftCols (List.ofFn (fun i => List.ofFn (B i))) j.val =
      List.ofFn (fun i => [B i j]) := by
  simp only [leftCols, List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  change [((List.ofFn (B i)).getD j.val false)] = _
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

theorem viewPackets_slots (v : View) (j : Fin v.2.2.1.length) :
    (viewPackets v)[j.val]'(by rw [viewPackets_length]; exact j.isLt) =
      viewPacket (v,v.2.2.1[j.val],j.val) := by
  simp [viewPackets]

theorem viewPacket_mass (x : ViewSlot) :
    value (viewPacket x).2.2.2 = value x.1.2.2.2.2 / 2 / x.1.2.2.1.length := by
  rcases x with ⟨⟨a,b,c,d,e,f⟩,g,h⟩
  simp only [viewPacket, value, Nat.cast_mul, div_div, mul_assoc, Nat.cast_ofNat]

abbrev CoefficientView := ℕ × (ℕ × (List ℕ × (NativeLegalLinearImage.Input × Fraction)))
def encCoefficientView : CoefficientView ↪ List Bool :=
  encPair encUnary (encPair encNat (encPair (encList encNat)
    (encPair NativeLegalLinearImage.encInput encFrac)))

def computeView (v : CoefficientView) : View :=
  (v.1,v.2.1,v.2.2.1,NativeLegalLinearImage.imageBasis v.2.2.2.1,v.2.2.2.2)

theorem computeView_polytime : ComputableInPolyTime computeView encCoefficientView encView := by
  have h : ComputableInPolyTime (id : CoefficientView → CoefficientView)
      encCoefficientView encCoefficientView := id'
  have he := h.snd'.snd'.snd'
  exact h.fst'.prod (h.snd'.fst'.prod (h.snd'.snd'.fst'.prod
    ((NativeLegalLinearImage.imageBasis_polytime.comp he.fst').prod he.snd')))

def makeViewPackets (v : CoefficientView) : List Packet :=
  viewPackets (computeView v)

theorem makeViewPackets_polytime :
    ComputableInPolyTime makeViewPackets encCoefficientView (encList encPacket) :=
  viewPackets_polytime.comp computeView_polytime

end HaltingLCS.NativeLegalViewPackets
