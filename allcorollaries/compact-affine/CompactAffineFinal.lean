import CompactAffineAmplified
import CompactAffineFixed

/-! One amplification count for the comparison-only verifier. The
absolute unamplified gap is an explicit premise. -/

namespace HaltingLCS.CompactAffineTransport

open Papers.LowTotalDegree.BCSHalting
open QuantumParallelRepetition

theorem uniform_comparison_9135_of_base_gap (g : ℝ) (hg : 0 < g) :
    ∃ k : ℕ, 0 < k ∧
      ∀ {X V : Type} [Fintype X] [Fintype V] [LinearOrder V] [Nonempty X]
        (D : BaseGame.Layout X V) (_h₃ : ∀ x, (D.support x).card = 3),
        g ≤ 1 - entangledValue (BaseGame.game D) →
          entangledValue (amplifiedGame D k) ≤ 9135 / 10000 :=
  fixed_amplified_of_amplification actualAmplification g hg

end HaltingLCS.CompactAffineTransport

#print axioms HaltingLCS.CompactAffineTransport.uniform_comparison_9135_of_base_gap
