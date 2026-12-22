import Mathlib.Computability.Halting

set_option autoImplicit false

namespace HaltingLCS

/-- Any RE predicate on a primitive-recursive coding extends to an RE
predicate on natural encodings, with undefined codes rejected. -/
theorem re_wire_extension {α : Type} [Primcodable α] {P : α → Prop} (hP : REPred P) :
    ∃ Q : ℕ → Prop, REPred Q ∧ ∀ x : α, Q (Encodable.encode x) ↔ P x := by
  let run (n : ℕ) : Part Unit :=
    (↑(Encodable.decode (α := α) n) : Part α).bind
      (fun x => Part.assert (P x) (fun _ => Part.some ()))
  have hr : Partrec run :=
    (Computable.decode (α := α)).ofOption.bind
      ((hP.comp (Computable.snd : Computable (Prod.snd : ℕ × α → α))).to₂)
  refine ⟨fun n => (run n).Dom,hr.dom_re,?_⟩
  intro x
  simp [run,Encodable.encodek,Part.assert]

end HaltingLCS

#print axioms HaltingLCS.re_wire_extension
