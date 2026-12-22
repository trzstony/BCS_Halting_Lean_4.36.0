import NativeCorollarySampler
import NativeCorollaryFairValue
import NativeCorollaryShortPerfect

set_option autoImplicit false
namespace HaltingLCS.NativeCorollarySampler

open Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition
open NativeCorollaryFairValue

variable {X : Type} [Fintype X] [Nonempty X] {V : Type} [Fintype V] [LinearOrder V]
variable (D : BaseGame.Layout X V) (h₃ : ∀ x, (D.support x).card = 3)
variable (e : X ≃ Fin (Fintype.card X))

theorem fairGame_perfect_of_operator {m : ℕ} (hm : 0 < m)
    (O : BaseGame.OperatorSolution D m) :
    ∃ S : Strategy (fairGame D h₃ e), S.winProbability = 1 := by
  obtain ⟨S,hS⟩ := CompactAffineTransport.compact_perfect_of_operator D h₃ hm O
  exact fair_perfect (G := CompactAffineTransport.compact D h₃) (H := fairGame D h₃ e) rfl (positive_supported D h₃ e) S hS

theorem fairGame_gap_of_base_gap {gap : ℝ}
    (hg : entangledValue (BaseGame.game D) ≤ 1-gap) :
    entangledValue (fairGame D h₃ e) ≤ 1-gap/2 := by
  have hNonneg := entangledValue_nonneg (BaseGame.game D)
  apply fair_value_le (G := CompactAffineTransport.compact D h₃) (H := fairGame D h₃ e) rfl
    (compact_weight_le D h₃ e)
  · rw [CompactAffineTransport.compact_value_eq]
    exact hg
  · linarith only [hg,hNonneg]

end HaltingLCS.NativeCorollarySampler

#print axioms HaltingLCS.NativeCorollarySampler.fairGame_perfect_of_operator
#print axioms HaltingLCS.NativeCorollarySampler.fairGame_gap_of_base_gap
