import CompactAffineTransport
import Papers.LowTotalDegree.BCSHalting.HaltingLCSBinaryComparison

/-! Assembly of width-three base transport and comparison-only soundness.
The last bridge between the abstract binary fiber and the numeric emitted
list, and the uniform base-game gap, are distinct obligations. -/

namespace HaltingLCS.CompactAffineTransport

open Papers.LowTotalDegree.BCSHalting
open QuantumParallelRepetition

variable {X V : Type} [Fintype X] [Fintype V] [LinearOrder V] [Nonempty X]

noncomputable abbrev amplifiedGame (D : BaseGame.Layout X V) (k : ℕ) :=
  HaltingLCSBinaryComparison.binaryGame
    (RepeatedAffineData.data (BaseAffineData.data D) k) (2 * k)

theorem amplified_sound (D : BaseGame.Layout X V) (h₃ : ∀ x, (D.support x).card = 3)
    (k : ℕ) (h : entangledValue (repeatedCompact D h₃ k) ≤ 1 / 1000000) :
    entangledValue (amplifiedGame D k) ≤ 9135 / 10000 :=
  HaltingLCSBinaryComparison.value_le_9135 _ (repeated_width_le D h₃) h

/-- Assuming the already known general-game repetition bound and a fixed
positive real gap, the exact binary comparison fiber reaches 0.9135 with
one repetition count for every width-three base input. -/
theorem fixed_amplified_of_amplification (hrep : GeneralRepetition) (g : ℝ) (hg : 0 < g) :
    ∃ k : ℕ, 0 < k ∧
      ∀ {X V : Type} [Fintype X] [Fintype V] [LinearOrder V] [Nonempty X]
        (D : BaseGame.Layout X V) (_h₃ : ∀ x, (D.support x).card = 3),
        g ≤ 1 - entangledValue (BaseGame.game D) →
          entangledValue (amplifiedGame D k) ≤ 9135 / 10000 := by
  obtain ⟨k, hk, hs⟩ := fixed_repetition_of_real_gap_of_amplification hrep g hg
  refine ⟨k, hk, ?_⟩
  intro X V _ _ _ _ D h₃ hgap
  exact amplified_sound D h₃ k (hs D h₃ hgap).le

end HaltingLCS.CompactAffineTransport

#print axioms HaltingLCS.CompactAffineTransport.amplified_sound
#print axioms HaltingLCS.CompactAffineTransport.fixed_amplified_of_amplification
