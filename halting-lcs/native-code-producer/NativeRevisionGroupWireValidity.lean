import NativeRevisionGroupWire

namespace HaltingLCS.NativeRevisionGroupSplit

def validNames (n : ℕ) (w : Word ℕ) : Prop := ∀ l ∈ w, l.1 < n

theorem splitWire_short_valid (n m i : ℕ) (w : Word ℕ)
    (hi : i < m) (h : w.length ≤ 5) (hv : validNames n w) :
    ∀ r ∈ splitWire (n,w,i), r.length ≤ 3 ∧ validNames (n+2*m) r := by
  have ha : n ≤ n+2*m := by omega
  have hf (b inv : Bool) : (fresh n i b inv).1 < n+2*m := by
    cases b <;> simp [fresh] <;> omega
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f,w⟩⟩⟩⟩⟩⟩
  all_goals simp [splitWire, validNames, fresh] at hv h ⊢
  all_goals try omega
  all_goals aesop (add safe (by omega))

theorem shortenWire_short_valid (p : Wire)
    (h : ∀ r ∈ p.2.1, r.length ≤ 5 ∧ validNames p.1 r)
    (hm : validNames p.1 p.2.2) :
    (∀ r ∈ (shortenWire p).2.1,
      r.length ≤ 3 ∧ validNames (shortenWire p).1 r) ∧
    validNames (shortenWire p).1 (shortenWire p).2.2 := by
  constructor
  · intro r hr
    obtain ⟨q,hq,hr⟩ := List.mem_flatMap.mp hr
    have hi : q.2 < p.2.1.length := List.snd_lt_of_mem_zipIdx hq
    have hq' := h _ (List.fst_mem_of_mem_zipIdx hq)
    exact splitWire_short_valid _ _ _ _ hi hq'.1 hq'.2 r hr
  · intro l hl
    have hh := hm l hl
    simp [shortenWire]
    omega

#print axioms splitWire_short_valid
#print axioms shortenWire_short_valid
end HaltingLCS.NativeRevisionGroupSplit
