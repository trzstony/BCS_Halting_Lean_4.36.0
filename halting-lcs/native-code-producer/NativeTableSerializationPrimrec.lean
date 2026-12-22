import NativeTableInterpreterCodec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Encoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Partrec

set_option autoImplicit false

namespace HaltingLCS.NativeTableSerializationPrimrec
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open NativeTableInterpreterCodec

theorem frame_primrec : Primrec frame :=
  Primrec.list_append.comp
    (Primrec.list_flatMap Primrec.id
      ((Primrec.list_cons.comp (Primrec.const true)
        (Primrec.list_cons.comp Primrec.snd (Primrec.const []))).to₂))
    (Primrec.const [false])

theorem pair_primrec {α β : Type} [Primcodable α] [Primcodable β]
    {ea : α ↪ List Bool} {eb : β ↪ List Bool} (ha : Primrec ea) (hb : Primrec eb) :
    Primrec (encPair ea eb) :=
  Primrec.list_append.comp (frame_primrec.comp (ha.comp Primrec.fst)) (hb.comp Primrec.snd)

theorem list_primrec {α : Type} [Primcodable α] {e : α ↪ List Bool}
    (h : Primrec e) : Primrec (encList e) :=
  Primrec.list_flatMap Primrec.id ((frame_primrec.comp (h.comp Primrec.snd)).to₂)

theorem option_primrec {α : Type} [Primcodable α] {e : α ↪ List Bool}
    (h : Primrec e) : Primrec (encOption e) :=
  (Primrec.option_casesOn Primrec.id (Primrec.const [])
    ((Primrec.list_cons.comp (Primrec.const true) (h.comp Primrec.snd)).to₂)).of_eq
    (fun o => by cases o <;> rfl)

theorem sign_primrec : Primrec encSign := by
  have hfin : Primrec fun s : SignType => signTypeEquivFin3 s :=
    Primrec.of_equiv (e := signTypeEquivFin3)
  exact (Primrec.cond
    ((Primrec.eq.comp hfin (Primrec.const 0)).decide)
    (Primrec.const (encSign SignType.zero))
    (Primrec.cond ((Primrec.eq.comp hfin (Primrec.const 1)).decide)
      (Primrec.const (encSign SignType.neg)) (Primrec.const (encSign SignType.pos)))).of_eq
    (fun s => by cases s <;> rfl)

theorem symbol_primrec : Primrec eSym := option_primrec primrec_encUnary

theorem key_primrec : Primrec eKey := by
  exact (pair_primrec primrec_encUnary
    (pair_primrec symbol_primrec (list_primrec symbol_primrec))).comp
      (Primrec.of_equiv (e := Key.equivTuple))

theorem act_primrec : Primrec eAct := by
  exact (pair_primrec sign_primrec
    (pair_primrec (list_primrec (pair_primrec (option_primrec symbol_primrec) sign_primrec))
      (pair_primrec symbol_primrec symbol_primrec))).comp
        (Primrec.of_equiv (e := Act.equivTuple))

/-- Explicit table wire: framed unary tape/state counts and the list of
  individually framed key/instruction records. This reproduces the pinned
  Universal.Complexity description encoding without importing its time bounds. -/
def eDesc : Desc ↪ List Bool :=
  Desc.equivTuple.toEmbedding.trans (encPair encUnary
    (encPair encUnary (encList (encPair eKey eAct))))

theorem desc_primrec : Primrec eDesc := by
  exact (pair_primrec primrec_encUnary
    (pair_primrec primrec_encUnary (list_primrec (pair_primrec key_primrec act_primrec)))).comp
      (Primrec.of_equiv (e := Desc.equivTuple))

theorem pack_primrec : Primrec pack := by
  unfold pack ofBits
  refine Primrec.list_foldr (h := fun _ p => Nat.bit p.1 p.2) (Primrec.list_append.comp Primrec.id (Primrec.const [true])) (Primrec.const 0) ?_
  exact ((Primrec.cond (Primrec.fst.comp Primrec.snd)
    (Primrec.nat_double_succ.comp (Primrec.snd.comp Primrec.snd))
    (Primrec.nat_double.comp (Primrec.snd.comp Primrec.snd))).to₂).of_eq
    (fun _ p => by rcases p with ⟨b,n⟩; cases b <;> rfl)

end HaltingLCS.NativeTableSerializationPrimrec
