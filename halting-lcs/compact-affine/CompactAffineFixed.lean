import CompactAffineTransport
import Papers.LowTotalDegree.BCSHalting.RepetitionTheorem

/-! Discharge the exact general-repetition premise via the previously
verified theorem. The gap is fixed before the row occurrence system. -/

namespace HaltingLCS.CompactAffineTransport

open Papers.LowTotalDegree.BCSHalting
open QuantumParallelRepetition

theorem actualAmplification : GeneralRepetition :=
  RepetitionIntegration.exists_uniform_count_sound

theorem exists_fixed_repetition_of_real_gap (g : ℝ) (hg : 0 < g) :
    ∃ k : ℕ, 0 < k ∧
      ∀ {X V : Type} [Fintype X] [Fintype V] [LinearOrder V] [Nonempty X]
        (D : BaseGame.Layout X V) (h₃ : ∀ x, (D.support x).card = 3),
        g ≤ 1 - entangledValue (BaseGame.game D) →
          entangledValue (repeatedCompact D h₃ k) < 1 / 1000000 :=
  fixed_repetition_of_real_gap_of_amplification actualAmplification g hg

end HaltingLCS.CompactAffineTransport

#print axioms HaltingLCS.CompactAffineTransport.actualAmplification
#print axioms HaltingLCS.CompactAffineTransport.exists_fixed_repetition_of_real_gap
