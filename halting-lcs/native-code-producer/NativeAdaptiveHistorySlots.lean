import NativeAdaptiveTranscriptCore

set_option autoImplicit false
namespace HaltingLCS.NativeAdaptiveTranscript
namespace Verifier

def partialPath (V : Verifier) (p : Prefix) (k : ℕ) : List Event :=
  ((List.range k).map (V.event p)).reverse

theorem partialPath_succ (V : Verifier) (p : Prefix) (k : ℕ) :
    V.partialPath p (k+1) = V.event p k :: V.partialPath p k := by
  simp [partialPath,List.range_succ]

theorem path_eq_partial (V : Verifier) (p : Prefix) :
    V.path p = V.partialPath p p.2.2.length := rfl

theorem prefixAt_prefixAt (p : Prefix) {i j : ℕ} (h : j ≤ i) :
    prefixAt (prefixAt p i) j = prefixAt p j := by
  simp [prefixAt,List.take_take,Nat.min_eq_left h]

theorem answerAt_prefixAt (p : Prefix) {i j : ℕ} (h : j < i) :
    answerAt (prefixAt p i) j = answerAt p j := by
  simp only [answerAt,prefixAt,List.getD_eq_getElem?_getD,List.getElem?_take_of_lt h]

theorem event_decode (V : Verifier) (p : Prefix) (i : ℕ) :
    Encodable.decode (α := ℕ × History × ℕ) (V.event p i).1 =
      some ((V.query (prefixAt p i)).1,
        V.localHistory (prefixAt p i) (V.query (prefixAt p i)).1,
        (V.query (prefixAt p i)).2) := by
  unfold event
  simp

def slots (V : Verifier) (p : Prefix) (k who : ℕ) : ℕ :=
  ((V.partialPath p k).filter fun e => e.2.1 = who).length

theorem slots_succ (V : Verifier) (p : Prefix) (k who : ℕ) :
    V.slots p (k+1) who =
      V.slots p k who + if (V.event p k).2.1 = who then 1 else 0 := by
  rw [slots,partialPath_succ]
  by_cases h : (V.event p k).2.1 = who <;> simp [h,slots]

theorem slots_le (V : Verifier) (p : Prefix) (k who : ℕ) :
    V.slots p k who ≤ k := by
  unfold slots
  exact (List.length_filter_le ..).trans (by simp [partialPath])

theorem localHistory_prefix (V : Verifier) (p : Prefix) (i who : ℕ) (hi : i ≤ p.2.2.length) :
    V.localHistory (prefixAt p i) who =
      ((List.range i).map fun j =>
        let q := V.query (prefixAt p j)
        if q.1 = who then [(q.2,answerAt p j)] else []).flatten := by
  unfold localHistory
  rw [show (prefixAt p i).2.2.length = i by simp [prefixAt,hi]]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro j hj
  have hj' := List.mem_range.mp hj
  rw [prefixAt_prefixAt p hj'.le,answerAt_prefixAt p hj']

theorem localHistory_length_slots (V : Verifier) (p : Prefix) (i who : ℕ)
    (hi : i ≤ p.2.2.length) :
    (V.localHistory (prefixAt p i) who).length = V.slots p i who := by
  rw [localHistory_prefix V p i who hi]
  clear hi
  induction i with
  | zero => simp [slots,partialPath]
  | succ k ih =>
    rw [List.range_succ,List.map_append,List.flatten_append,List.length_append,ih,slots_succ]
    change _ = _ + if (V.query (prefixAt p k)).1 = who then 1 else 0
    by_cases h : (V.query (prefixAt p k)).1 = who <;> simp [h]

/-- The history index supplied to the quantum prover identifies exactly the
number of its earlier turns, irrespective of hidden global scheduling. -/
theorem event_history_slot (V : Verifier) (p : Prefix) (i : ℕ) (hi : i ≤ p.2.2.length) :
    ((Encodable.decode (α := ℕ × History × ℕ) (V.event p i).1).map
      (fun h => h.2.1.length)) = some (V.slots p i (V.event p i).2.1) := by
  rw [event_decode]
  simp only [Option.map_some]
  exact congrArg some (localHistory_length_slots V p i _ hi)

end Verifier
end HaltingLCS.NativeAdaptiveTranscript
#print axioms HaltingLCS.NativeAdaptiveTranscript.Verifier.event_history_slot
