import Mathlib.Computability.Halting

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000
namespace HaltingLCS.GenericWire
variable {α β : Type} [Primcodable α] [Inhabited α] [Primcodable β] [DecidableEq β]
variable (encoding : α ↪ β)

/-- The framed bit representation has a partial computable inverse.  This
inverse merely witnesses recursive enumerability; there is no requirement
that it decide the domain or run in polynomial time. -/
def binaryReadback (bits : β) : Part (α) :=
  Nat.rfindOpt fun n =>
    let w := (Encodable.decode (α := α) n).getD default
    if encoding w = bits then some w else none

theorem binaryReadback_partrec (hEnc : Computable encoding) : Partrec (binaryReadback encoding) := by
  let test (p : β × ℕ) : Option (α) :=
    let w := (Encodable.decode (α := α) p.2).getD default
    if encoding w = p.1 then some w else none
  have hdec : Computable fun p : β × ℕ => (Encodable.decode (α := α) p.2).getD default :=
    ((Primrec.option_getD.comp Primrec.decode (Primrec.const (default : α))).comp Primrec.snd).to_comp
  have hEq : Computable fun p : β × ℕ => decide (encoding ((Encodable.decode
      (α := α) p.2).getD default) = p.1) :=
    (Primrec.eq (α := β)).decide.to_comp.comp (hEnc.comp hdec) Computable.fst
  have ht := (Computable.cond hEq (Primrec.option_some.to_comp.comp hdec) (Computable.const none)).of_eq
    (g := test) fun p => by
      unfold test
      by_cases h : encoding ((Encodable.decode (α := α) p.2).getD default) = p.1 <;> simp [h]
  exact Partrec.rfindOpt ht.to₂

theorem binaryReadback_sound {bits : β} {L : α} (h : L ∈ binaryReadback encoding bits) :
    encoding L = bits := by
  obtain ⟨n, hn⟩ := Nat.rfindOpt_spec h
  dsimp at hn
  split at hn
  · rename_i he
    exact (congrArg encoding (Option.some.inj hn).symm).trans he
  · simp at hn

theorem binaryReadback_complete (L : α) :
    L ∈ binaryReadback encoding (encoding L) := by
  have hdom : (binaryReadback encoding (encoding L)).Dom := by
    unfold binaryReadback
    apply Nat.rfindOpt_dom.mpr
    exact ⟨Encodable.encode L,L,by simp [Encodable.encodek]⟩
  have hmem := Part.get_mem hdom
  have he := encoding.injective (binaryReadback_sound encoding hmem)
  exact Eq.mp (congrArg (fun z => z ∈ binaryReadback encoding (encoding L)) he) hmem

/-- An RE predicate of lists becomes an RE predicate of exactly their
framed bit strings, with malformed strings outside the accepted language. -/
theorem rePred_image (hEnc : Computable encoding) {P : α → Prop} (hP : REPred P) :
    REPred (fun bits => ∃ L : α, encoding L = bits ∧ P L) := by
  let run (bits : β) : Part Unit := (binaryReadback encoding bits).bind
    (fun w => Part.assert (P w) fun _ => Part.some ())
  have hR : Partrec run :=
    (binaryReadback_partrec encoding hEnc).bind ((hP.comp
      (Computable.snd : Computable (Prod.snd : β × α → α))).to₂)
  apply hR.dom_re.of_eq
  intro bits
  simp only [run,Part.bind_dom]
  constructor
  · rintro ⟨hw,h⟩
    exact ⟨_,binaryReadback_sound encoding (Part.get_mem hw),by simpa [Part.assert] using h⟩
  · rintro ⟨w,rfl,h⟩
    obtain ⟨hw,he⟩ := binaryReadback_complete encoding w
    exact ⟨hw,by simpa [he,Part.assert] using h⟩

end HaltingLCS.GenericWire

#print axioms HaltingLCS.GenericWire.rePred_image
