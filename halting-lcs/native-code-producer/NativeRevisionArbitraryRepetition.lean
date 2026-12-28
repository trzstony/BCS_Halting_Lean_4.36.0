import NativeRevisionTighterGap
import NativeRevisionRepetitionCore

/-! A single repetition threshold works for every larger k, uniformly
over every base game with the same positive gap and fixed answer sizes.
This supplies the arbitrary epsilon in the revised trilinear theorem
and can be used simultaneously with the 0.9134 numerical target. -/
set_option maxHeartbeats 400000
namespace HaltingLCS.NativeRevisionArbitraryRepetition

open Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition
open CompactAffineTransport RepetitionGapArithmetic

theorem all_large_repetitions_below (gap target : ℝ)
    (hg : 0 < gap) (ht : 0 < target) :
    ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k ≥ k₀,
      ∀ {X V : Type} [Fintype X] [Fintype V] [LinearOrder V] [Nonempty X]
        (D : BaseGame.Layout X V) (h₃ : ∀ x, (D.support x).card = 3),
        gap ≤ 1 - entangledValue (BaseGame.game D) →
        entangledValue (repeatedCompact D h₃ k) ≤ target := by
  exact NativeRevisionRepetitionCore.all_large_repetitions_below_of_exponential
    distributionUniformExponential gap target hg ht

theorem all_large_simultaneous (gap ε : ℝ) (hg : 0 < gap) (hε : 0 < ε) :
    ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k ≥ k₀,
      ∀ {X V : Type} [Fintype X] [Fintype V] [LinearOrder V] [Nonempty X]
        (D : BaseGame.Layout X V) (h₃ : ∀ x, (D.support x).card = 3),
        gap ≤ 1 - entangledValue (BaseGame.game D) →
        entangledValue (amplifiedGame D k) ≤ 9134 / 10000 ∧
        Real.sqrt (entangledValue (repeatedCompact D h₃ k)) ≤ ε := by
  obtain ⟨k₀,hk₀,H⟩ := all_large_repetitions_below gap (min (1/4000000) (ε^2)) hg
    (lt_min (by norm_num) (by positivity))
  refine ⟨k₀,hk₀,?_⟩
  intro k hk X V _ _ _ _ D h₃ hD
  have hb := H k hk D h₃ hD
  refine ⟨NativeRevisionTighterGap.value_le_9134 _ (repeated_width_le D h₃)
    (hb.trans (min_le_left _ _)),?_⟩
  rw [Real.sqrt_le_iff]
  exact ⟨hε.le,hb.trans (min_le_right _ _)⟩

end HaltingLCS.NativeRevisionArbitraryRepetition

#print axioms HaltingLCS.NativeRevisionArbitraryRepetition.all_large_repetitions_below
#print axioms HaltingLCS.NativeRevisionArbitraryRepetition.all_large_simultaneous
