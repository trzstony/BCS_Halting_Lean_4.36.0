import NativeCompleteHonestCatalogue
import NativeCodeExtrasCorrect

/-! Every emitted label has the declared basis rank. This statement
requires no geometric or fullness hypotheses: each label reads exactly
one bit per recorded basis row. -/
set_option autoImplicit false
set_option maxHeartbeats 220000
namespace HaltingLCS.NativeCompleteHonestCatalogue

open NativeHonestDualCatalogue (Question produce ordered entries entry label)

private theorem cvyCount (p : NativeCVYHonestCatalogue.Build) (q : Question)
    (h : q ∈ NativeCVYHonestCatalogue.fromDraws p) :
    q.2.2.2.2.length = p.1.1.length := by
  obtain ⟨d,_,k,_,rfl⟩ := (NativeCVYHonestCatalogue.fromDraws_mem p q).mp h
  cases k <;> simp [NativeCVYHonestCatalogue.question,
    NativeCVYHonestCatalogue.aliceQuestion, NativeCVYHonestCatalogue.bobQuestion,
    NativeCVYHonestCatalogue.prepareBuild, NativeCVYHonestCatalogue.rows,
    NativeCVYHonestCatalogue.states]

private theorem shortCount (x : Ready) (q : Question)
    (h : q ∈ NativeShortHonestCatalogue.questions (x.2.2,tables x.1)) :
    q.2.2.2.2.length = x.1.1.length := by
  unfold NativeShortHonestCatalogue.questions at h
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
  simp [NativeShortHonestCatalogue.question, NativeShortHonestCatalogue.fromPrepared,
    NativeShortHonestCatalogue.answers, tables]

theorem ready_label_widths (x : Ready) : NativeCodeExtras.Widths (emit x).2 := by
  intro a ha
  change a ∈ (ordered (questions x)).map Prod.snd at ha
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
  unfold ordered at hz
  obtain ⟨q,hq,hz⟩ := List.mem_flatMap.mp hz
  unfold entries at hz
  obtain ⟨m,_,rfl⟩ := List.mem_map.mp hz
  change (label (q,m)).length = x.1.1.length
  unfold label
  rw [List.length_map]
  unfold questions at hq
  rcases List.mem_append.mp hq with h | h
  · exact cvyCount (x.1,x.2.1) q h
  · exact shortCount x q h

end HaltingLCS.NativeCompleteHonestCatalogue

#print axioms HaltingLCS.NativeCompleteHonestCatalogue.ready_label_widths
