import NativeCorollaryUnamplifiedPacked
import NativeCorollaryFairShortGame

set_option autoImplicit false
set_option maxHeartbeats 250000
namespace HaltingLCS.NativeHaltingLCSSpecification.Packed

open Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition
open NativeActualRootPackets NativeRowSyntax SortedBaseRows ConcreteBaseLayout ExplicitCompiler
open NativeCorollarySampler

noncomputable section

def packedFairGame {out : Array BaseRow} {B : ℕ} (fit : Fits out B) (sorted : Sorted out)
    [Nonempty (Fin out.size)] := fairGame (ConcreteBaseLayout.layout out B fit sorted)
      (layout_width out B fit sorted) (finCongr (Fintype.card_fin _).symm)

inductive FairPromise (out : Array BaseRow) (gap : ℝ) (yes : Prop) : Prop
  | intro (B : ℕ) (fit : Fits out B) (sorted : Sorted out)
      (N : Nonempty (Fin out.size)) :
      (let _ := N; yes → ∃ S : Strategy (packedFairGame fit sorted), S.winProbability = 1) →
      (let _ := N; ¬ yes → entangledValue (packedFairGame fit sorted) ≤ 1-gap/2) →
      FairPromise out gap yes

theorem BasePromise.toFair {out : Array BaseRow} {gap : ℝ} {yes : Prop}
    (H : BasePromise out gap yes) : FairPromise out gap yes := by
  obtain ⟨B,hB,hS,N,hY,hN⟩ := H
  refine ⟨B,hB,hS,N,?_,?_⟩
  · intro _ hy
    obtain ⟨d,hd,⟨O⟩⟩ := hY hy
    exact fairGame_perfect_of_operator _ _ _ hd O
  · intro _ hn
    exact fairGame_gap_of_base_gap _ _ _ (hN hn)

variable {nq ns : ℕ}
variable (eq : BinaryPairedPrefix.States ≃ Fin nq)
variable (es : BinaryUniversalPrefix.Tape ≃ Fin ns)

theorem unamplifiedCompiler_fair :
    ∃ gap : ℝ, 0 < gap ∧ ∀ p : RawInput,
      FairPromise (sortAll (baseArray (unamplifiedCompiler eq es p))) gap (halts p) := by
  obtain ⟨g,hg,h⟩ := unamplifiedCompiler_correct eq es
  exact ⟨g,hg,fun p => (h p).toFair⟩

end
end HaltingLCS.NativeHaltingLCSSpecification.Packed

#print axioms HaltingLCS.NativeHaltingLCSSpecification.Packed.unamplifiedCompiler_fair
