import NativeHaltingLCSGroupWire

open Papers.LowTotalDegree.BCSHalting
namespace HaltingLCS.NativeGroupGameSupport
noncomputable section
open NativeHaltingLCSSpecification NativeFinalListGame NativeRowSyntax
open ThreeVariableVerifierCore SampledComparisonGame OrderedEmitValue
open NumericWireCode VerifierWireFormat

variable (L : List FinalWord) [Nonempty (Fin (Decoded L).length)]

def equation (i : Fin (Decoded L).length) : Equation (Variable (Decoded L)) :=
  (fun s => send (Decoded L) (s,i), ((Decoded L).get i).rhs)

def code (v : Variable (Decoded L)) : ℕ := Encodable.encode (encodeName v.val)

theorem support_slot (x : Fin (Decoded L).length) (v : Variable (Decoded L))
    (h : 0 < (NativeFinalListGame.game (Decoded L)).questionWeight x v) :
    ∃ i : Fin 3, send (Decoded L) (i,x) = v := by
  classical
  by_contra! hn
  change 0 < pushedWeight (fun _ => listMass (Decoded L)) Prod.snd (send (Decoded L)) x v at h
  unfold pushedWeight at h
  have hz (p : Fin 3 × Fin (Decoded L).length) :
      ¬ (p.2 = x ∧ send (Decoded L) p = v) := by
    rcases p with ⟨s,i⟩
    rintro ⟨h₁,h₂⟩
    exact hn s (h₁ ▸ h₂)
  simp [hz] at h

theorem support (hL : ∀ r ∈ L, ValidEncodedRow r)
    (x : Fin (Decoded L).length) (v : Variable (Decoded L))
    (h : 0 < (NativeFinalListGame.game (Decoded L)).questionWeight x v) :
    ∃ r ∈ groupRows L, (∀ j, (realize r).atSlot j = code L ((equation L x).1 j)) ∧
      (realize r).rhs = (equation L x).2 ∧ ∃ i, (equation L x).1 i = v := by
  let i : Fin L.length := ⟨x.val, by simpa only [Decoded, List.length_map] using x.isLt⟩
  let r := L.get i
  have hr : r ∈ L := List.get_mem _ _
  have he : (Decoded L).get x = decode r := by
    change (L.map decode)[x.val] = decode L[i.val]
    rw [List.getElem_map]
  have hvalid := hL r hr
  refine ⟨toGroupRow r, List.mem_map_of_mem hr, ?_, ?_, support_slot L x v h⟩
  · intro j
    change (realize (toGroupRow r)).atSlot j =
      Encodable.encode (encodeName (literalNameAt ((Decoded L).get x) j))
    rw [he]
    obtain ⟨h₀,h₁,h₂⟩ := hvalid
    fin_cases j
    · change Encodable.encode r.1 = Encodable.encode (encodeName (decodeName r.1))
      apply congrArg Encodable.encode
      simp only [decodeName, h₀, ite_true, encodeName]
      exact Prod.ext h₀ rfl
    · change Encodable.encode r.2.1 = Encodable.encode (encodeName (decodeName r.2.1))
      apply congrArg Encodable.encode
      simp only [decodeName, h₁, Nat.one_ne_zero, ite_false, ite_true, encodeName]
      exact Prod.ext h₁ rfl
    · change Encodable.encode r.2.2.1 = Encodable.encode (encodeName (decodeName r.2.2.1))
      apply congrArg Encodable.encode
      rw [decodeName, h₂]
      change r.2.2.1 = (2, r.2.2.1.2)
      exact Prod.ext h₂ rfl
  · change r.2.2.2 = ((Decoded L).get x).rhs
    rw [he]
    rfl

theorem accept_eq (hL : ∀ r ∈ L, ValidEncodedRow r)
    (x : Fin (Decoded L).length) (v : Variable (Decoded L)) (a : Answer) (b : Bool)
    (h : 0 < (NativeFinalListGame.game (Decoded L)).questionWeight x v) :
    (NativeFinalListGame.game (Decoded L)).predicate x v a b =
    accept (equation L x) v a b := by
  obtain ⟨j,rfl⟩ := support_slot L x v h
  let i : Fin L.length := ⟨x.val, by simpa only [Decoded, List.length_map] using x.isLt⟩
  let r := L.get i
  have hr : r ∈ L := List.get_mem _ _
  have he : (Decoded L).get x = decode r := by
    change (L.map decode)[x.val] = decode L[i.val]
    rw [List.getElem_map]
  have hslot (s : Fin 3) : nameSlot (send (Decoded L) (s,x)).val = s := by
    change nameSlot (literalNameAt ((Decoded L).get x) s) = s
    rw [he]
    exact literal_slot_of_valid r (hL r hr) s
  have hinj : Function.Injective (equation L x).1 := by
    intro j k h
    exact (hslot j).symm.trans ((congrArg (nameSlot ∘ Subtype.val) h).trans (hslot k))
  rw [show send (Decoded L) (j,x) = (equation L x).1 j from rfl, accept_slot_eq _ hinj]
  change decide (parity3 a = ((Decoded L).get x).rhs ∧
    responseAtSlot a (nameSlot (send (Decoded L) (j,x)).val) = b) = _
  rw [hslot]
  rfl

end
end HaltingLCS.NativeGroupGameSupport
