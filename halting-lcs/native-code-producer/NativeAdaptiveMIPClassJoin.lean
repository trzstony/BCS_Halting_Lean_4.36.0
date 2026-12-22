import NativeAdaptiveMIPClass
import NativeMIPVerifierPredicates

set_option autoImplicit false
namespace HaltingLCS.NativeAdaptiveTranscript

/-- Purely logical class embedding, reducing the task to a precise
two-question strategy-score equivalence. The concrete equivalence is
separately checked from local tensor and dilation calculations. -/
theorem oneRound_to_adaptive_of_score_iff
    (hbridge : ∀ (V : OneRound) (w : Input) (t : ℝ),
      t < NativeMIPFairGame.value (NativeMIPFairGame.data V w) ↔
        physicalWinAbove (ofOneRound V) t w)
    {P : Input → Prop} (h : NativeMIPFairGame.MIPStarOneRound P) : MIPStar P := by
  obtain ⟨V,hV⟩ := h
  refine ⟨ofOneRound V,ofOneRound_polynomial V,ofOneRound_wellFormed V,fun w => ⟨?_,?_⟩⟩
  · intro hp t ht
    exact (hbridge V w t).mp (ht.trans_le ((hV w).1 hp))
  · intro hn hs
    exact (not_lt_of_ge ((hV w).2 hn)) ((hbridge V w (1/2)).mpr hs)

end HaltingLCS.NativeAdaptiveTranscript
#print axioms HaltingLCS.NativeAdaptiveTranscript.oneRound_to_adaptive_of_score_iff
