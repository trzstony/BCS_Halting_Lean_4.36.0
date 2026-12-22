import NativeAdaptiveProgramData

set_option autoImplicit false
namespace HaltingLCS.NativeAdaptiveTranscript

def Verifier.WellFormed (V : Verifier) : Prop :=
  ∀ w : Input, ∀ seed < V.seedCount w, ∀ pre : List ℕ,
    pre.length < V.rounds w → (∀ a ∈ pre, a < V.answerCount w) →
      (V.query (w,seed,pre)).1 < V.provers w

theorem Verifier.acceptedPaths_origin (V : Verifier) (w : Input)
    {path : List Event} (h : path ∈ V.acceptedPaths w) :
    ∃ seed < V.seedCount w, ∃ a : List ℕ,
      a.length = V.rounds w ∧ (∀ x ∈ a, x < V.answerCount w) ∧
      V.accept (w,seed,a) = true ∧ path = V.path (w,seed,a) := by
  unfold Verifier.acceptedPaths at h
  obtain ⟨p,hp,h⟩ := List.mem_flatten.mp h
  obtain ⟨seed,hseed,rfl⟩ := List.mem_map.mp hp
  have hs := List.mem_range.mp hseed
  unfold Verifier.acceptedForSeed at h
  obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp h
  obtain ⟨ht,hbound⟩ := tuples_mem.mp ha
  by_cases hacc : V.accept (w,seed,a) = true
  · simp [hacc] at h
    exact ⟨seed,hs,a,ht,hbound,hacc,h⟩
  · simp [hacc] at h

theorem Verifier.accepted_event_party (V : Verifier) (hw : V.WellFormed)
    (w : Input) {l : List Event} (hl : l ∈ V.acceptedPaths w)
    {e : Event} (he : e ∈ l) : e.2.1 < V.provers w := by
  obtain ⟨s,hs,a,ha,hbits,hacc,rfl⟩ := V.acceptedPaths_origin w hl
  unfold Verifier.path at he
  rw [List.mem_reverse] at he
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
  have hi' : i < a.length := List.mem_range.mp hi
  exact hw w s hs (a.take i) (by simp [List.length_take,ha]; omega)
    (fun x hx => hbits x (List.mem_of_mem_take hx))

theorem Verifier.accepted_event_answer (V : Verifier)
    (w : Input) {l : List Event} (hl : l ∈ V.acceptedPaths w)
    {e : Event} (he : e ∈ l) : e.2.2 < V.answerCount w := by
  obtain ⟨s,hs,a,ha,hbits,hacc,rfl⟩ := V.acceptedPaths_origin w hl
  unfold Verifier.path at he
  rw [List.mem_reverse] at he
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
  have hi' : i < a.length := List.mem_range.mp hi
  change a.getD i 0 < V.answerCount w
  rw [List.getD_eq_getElem?_getD, getElem?_pos a i hi',Option.getD_some]
  exact hbits _ (List.getElem_mem _)

theorem sparse_length (s : Geometry) : (sparse s).length = globalDim s := by
  simp [sparse]

theorem sparse_row_length (s : Geometry) {r : List (Option (ℕ × ℕ))}
    (hr : r ∈ sparse s) : r.length = globalDim s := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
  simp

theorem sparse_entry_bounded (s : Geometry) (hd : 0 < s.1)
    {r : List (Option (ℕ × ℕ))} (hr : r ∈ sparse s) {i j : ℕ}
    (hij : some (i,j) ∈ r) : i < s.1 ∧ j < s.1 := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
  obtain ⟨y,hy,he⟩ := List.mem_map.mp hij
  unfold select at he
  dsimp only at he
  split at he
  · injection he with he'
    injection he' with hi hj
    rw [← hi,← hj]
    exact ⟨Nat.mod_lt _ hd,Nat.mod_lt _ hd⟩
  · contradiction

theorem Verifier.rawPath_step_shape (V : Verifier) (p : Input × ℕ) {l : RawPath}
    (hl : l ∈ V.rawPaths p) {s : RawStep} (hs : s ∈ l) :
    s.2.length = p.2 ^ V.provers p.1 ∧
      (∀ r ∈ s.2, r.length = p.2 ^ V.provers p.1) := by
  obtain ⟨events,he,rfl⟩ := List.mem_map.mp hl
  obtain ⟨e,he',rfl⟩ := List.mem_map.mp hs
  constructor
  · exact sparse_length _
  · intro r hr
    exact sparse_row_length _ hr

theorem Verifier.rawPath_step_entries (V : Verifier) (p : Input × ℕ) (hd : 0 < p.2)
    {l : RawPath} (hl : l ∈ V.rawPaths p) {s : RawStep} (hs : s ∈ l)
    {r : List (Option (ℕ × ℕ))} (hr : r ∈ s.2) {i j : ℕ} (hij : some (i,j) ∈ r) :
    i < p.2 ∧ j < p.2 := by
  obtain ⟨events,he,rfl⟩ := List.mem_map.mp hl
  obtain ⟨e,he',rfl⟩ := List.mem_map.mp hs
  exact sparse_entry_bounded _ hd hr hij

end HaltingLCS.NativeAdaptiveTranscript
#print axioms HaltingLCS.NativeAdaptiveTranscript.Verifier.accepted_event_party
#print axioms HaltingLCS.NativeAdaptiveTranscript.Verifier.rawPath_step_entries
