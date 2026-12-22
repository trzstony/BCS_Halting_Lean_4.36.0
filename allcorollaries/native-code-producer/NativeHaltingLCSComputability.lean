import NativeHaltingLCSStatement
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Partrec

set_option autoImplicit false

namespace HaltingLCS.NativeHaltingLCSSpecification

open Turing.MultiTapeTM
open NativeActualRootPackets (encRaw RawInput)
open NativeRowEmitter (nameEncoding finalEncoding)
open NativeRowSyntax (NameWord FinalWord)

private def increment (l : List Bool) : List Bool :=
  l.recOn [true] fun b t r => bif b then false :: r else true :: t

private theorem increment_rec : Primrec increment := by
  unfold increment
  exact Primrec.list_rec Primrec.id (Primrec.const [true]) ((Primrec.cond (Primrec.fst.comp Primrec.snd)
    (Primrec.list_cons.comp (Primrec.const false) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    (Primrec.list_cons.comp (Primrec.const true) (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))).to₂)

private theorem increment_eq (l : List Bool) : increment l = NatSucc.incr true l := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [increment, NatSucc.incr, ← ih]

theorem primrec_binaryNat : Primrec encNat := by
  have h : Primrec (Nat.rec ([] : List Bool) (fun _ l => increment l)) :=
    Primrec.nat_rec₁ [] (increment_rec.comp Primrec.snd).to₂
  apply h.of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    change increment (Nat.rec [] (fun _ l => increment l) n) = encNat (n + 1)
    rw [ih, encNat_apply, encNat_apply, increment_eq, NatSucc.bits_succ]

private theorem frame_rec : Primrec frame :=
  Primrec.list_append.comp (Primrec.list_flatMap Primrec.id
    ((Primrec.list_cons.comp (Primrec.const true)
      (Primrec.list_cons.comp Primrec.snd (Primrec.const []))).to₂)) (Primrec.const [false])

theorem primrec_framedList {A : Type} [Primcodable A] {e : A ↪ List Bool}
    (he : Primrec e) : Primrec (encList e) :=
  Primrec.list_flatMap Primrec.id ((frame_rec.comp he).comp Primrec.snd).to₂

private theorem encPair_rec {A B : Type} [Primcodable A] [Primcodable B]
    {e : A ↪ List Bool} {g : B ↪ List Bool}
    (he : Primrec e) (hg : Primrec g) : Primrec (encPair e g) :=
  Primrec.list_append.comp (frame_rec.comp (he.comp Primrec.fst)) (hg.comp Primrec.snd)

theorem final_encoding_computable : Computable (encList finalEncoding) := by
  have hname : Primrec nameEncoding :=
    encPair_rec primrec_binaryNat
      (encPair_rec (primrec_framedList primrec_binaryNat) primrec_binaryNat)
  have hb : Primrec encBool :=
    (Primrec.list_cons.comp Primrec.id (Primrec.const [])).of_eq fun b => rfl
  exact (primrec_framedList
    (encPair_rec hname (encPair_rec hname (encPair_rec hname hb)))).to_comp

theorem compiler_computable {f : RawInput → List FinalWord} (hf : Correct f) :
    Computable f := by
  have hi : Computable encRaw := (encPair_rec primrec_binaryNat primrec_binaryNat).to_comp
  have he := final_encoding_computable
  let e := encList finalEncoding
  have hout : Computable fun a => e (f a) := hf.1.isComputable.computable_enc hi
  let test (a : RawInput) (n : ℕ) : Option (List FinalWord) :=
    let b := (Encodable.decode (α := List FinalWord) n).getD []
    if e b = e (f a) then some b else none
  have hdec : Computable fun p : RawInput × ℕ => (Encodable.decode (α := List FinalWord) p.2).getD [] :=
    ((Primrec.option_getD.comp Primrec.decode (Primrec.const ([] : List FinalWord))).comp Primrec.snd).to_comp
  have ht : Computable₂ test :=
    ((Computable.cond
      ((Primrec.eq (α := List Bool)).decide.to_comp.comp (he.comp hdec) (hout.comp Computable.fst))
      (Primrec.option_some.to_comp.comp hdec) (Computable.const none)).of_eq (fun p => by
          change (bif decide (e _ = e _) then some _ else none) = test p.1 p.2
          unfold test
          by_cases h : e ((Encodable.decode (α := List FinalWord) p.2).getD []) = e (f p.1) <;> simp [h])).to₂
  apply (Partrec.rfindOpt ht).of_eq
  intro a
  apply Part.ext
  intro b
  change b ∈ Nat.rfindOpt (test a) ↔ b ∈ Part.some (f a)
  rw [Part.mem_some_iff]
  constructor
  · intro h
    obtain ⟨n, hn⟩ := Nat.rfindOpt_spec h
    dsimp [test] at hn
    split at hn
    · rename_i hh
      exact (Option.some.inj hn).symm.trans (e.injective hh)
    · simp at hn
  · rintro rfl
    have hdom : (Nat.rfindOpt (test a)).Dom := by
      apply Nat.rfindOpt_dom.mpr
      exact ⟨Encodable.encode (f a), f a, by simp [test, Encodable.encodek]⟩
    have hm := Part.get_mem hdom
    obtain ⟨n, hn⟩ := Nat.rfindOpt_spec hm
    dsimp [test] at hn
    split at hn
    · rename_i hh
      have hEq := (Option.some.inj hn).symm.trans (e.injective hh)
      exact hEq ▸ hm
    · simp at hn

end HaltingLCS.NativeHaltingLCSSpecification

#print axioms HaltingLCS.NativeHaltingLCSSpecification.compiler_computable
