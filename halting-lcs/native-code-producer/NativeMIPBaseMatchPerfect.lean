import NativeMIPBaseMatchValue

set_option autoImplicit false
namespace HaltingLCS.NativeMIPRepeatedCodec.Match

open NativeMIPVerifierCode NativeMIPFairGame
open Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition
noncomputable section

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y]
variable [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
variable {V : Verifier} {w : Input} {G : Game X Y A B}

theorem perfect (M : Match V w G) (S₀ : Strategy G) (hS : S₀.winProbability = 1) :
    ∃ T : S (data V w), score (data V w) T = 1 := by
  obtain ⟨T,hT⟩ := NativeMIPFairPadding.perfect_padded G M.xEmb M.yEmb M.aEmb M.bEmb S₀ hS
  obtain ⟨U,hU⟩ := VidickGameValueBridge.exists_vidick_strategy M.paddedGame T
  let W : S (data V w) := NativeMIPFairMerge.onGame U
  refine ⟨W,?_⟩
  rw [score_eq_game V w M.paddedVidick M.mass_merge M.predicate_merge]
  exact hU.trans hT

end
end HaltingLCS.NativeMIPRepeatedCodec.Match

#print axioms HaltingLCS.NativeMIPRepeatedCodec.Match.perfect
