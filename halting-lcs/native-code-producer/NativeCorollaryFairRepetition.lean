import NativeCorollaryFairPacked
import CompactAffineFixed
import Papers.LowTotalDegree.BCSHalting.PerfectRepetition

/-! Independent repeated play reduces the unrepeated fair sampler's
absolute gap to the conventional at-most-one-half threshold. The
unrepeated short-answer theorem is left unchanged. -/
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 300000
namespace HaltingLCS.NativeHaltingLCSSpecification.Packed

open Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition
open NativeActualRootPackets NativeRowSyntax SortedBaseRows ConcreteBaseLayout ExplicitCompiler

noncomputable section

theorem fixed_half_repetition_for_short_games (gap : ℝ) (hg : 0 < gap) :
    ∃ k : ℕ, 0 < k ∧
      ∀ {X Y : Type} [Fintype X] [Fintype Y]
        (G : Game X Y (Fin 2 → ZMod 2) (Fin 1 → ZMod 2)),
        entangledValue G ≤ 1-gap/2 → entangledValue (G.repeat k) ≤ 1/2 := by
  obtain ⟨g,hg₀,hg₁⟩ := exists_rat_btwn (show 0 < gap/2 by positivity)
  obtain ⟨C,hC,_,hs⟩ := CompactAffineTransport.actualAmplification
  have hC' : 0 < C := by exact_mod_cast hC
  have hg' : 0 < g := by exact_mod_cast hg₀
  let k := RepetitionGapArithmetic.count C g 8
  refine ⟨k,(RepetitionGapArithmetic.count_spec C g 8 hC' hg' (by decide)).1,?_⟩
  intro X Y _ _ G hG
  have hh : (g : ℝ) ≤ 1 - entangledValue G := by linarith
  have h := hs ⟨fun _ => 0⟩ ⟨fun _ => 0⟩ G g hg₀ hh
  rw [CompactAffineTransport.answer_card] at h
  exact h.le.trans (by norm_num)

inductive RepeatedPromise (out : Array BaseRow) (k : ℕ) (yes : Prop) : Prop
  | intro (B : ℕ) (fit : Fits out B) (sorted : Sorted out)
      (N : Nonempty (Fin out.size)) :
      (let _ := N; yes →
        ∃ S : Strategy ((packedFairGame fit sorted).repeat k), S.winProbability = 1) →
      (let _ := N; ¬ yes → entangledValue ((packedFairGame fit sorted).repeat k) ≤ 1/2) →
      RepeatedPromise out k yes

theorem FairPromise.toRepeated {out : Array BaseRow} {gap : ℝ} {yes : Prop} (k : ℕ)
    (H : FairPromise out gap yes)
    (hAmp : ∀ {X Y : Type} [Fintype X] [Fintype Y]
        (G : Game X Y (Fin 2 → ZMod 2) (Fin 1 → ZMod 2)),
        entangledValue G ≤ 1-gap/2 → entangledValue (G.repeat k) ≤ 1/2) :
    RepeatedPromise out k yes := by
  obtain ⟨B,fit,sorted,N,hY,hNo⟩ := H
  refine ⟨B,fit,sorted,N,?_,?_⟩
  · intro _ hp
    obtain ⟨S,hS⟩ := hY hp
    exact ⟨PerfectRepetition.repeatedStrategy S k,PerfectRepetition.repeatedStrategy_perfect S hS k⟩
  · intro _ hn
    exact hAmp _ (hNo hn)

variable {nq ns : ℕ}
variable (eq : BinaryPairedPrefix.States ≃ Fin nq)
variable (es : BinaryUniversalPrefix.Tape ≃ Fin ns)

theorem unamplifiedCompiler_repeated_half :
    ∃ k : ℕ, 0 < k ∧ ∀ p : RawInput,
      RepeatedPromise (sortAll (baseArray (unamplifiedCompiler eq es p))) k (halts p) := by
  obtain ⟨gap,hgap,h⟩ := unamplifiedCompiler_fair eq es
  obtain ⟨k,hk,hAmp⟩ := fixed_half_repetition_for_short_games gap hgap
  exact ⟨k,hk,fun p => (h p).toRepeated k hAmp⟩

end
end HaltingLCS.NativeHaltingLCSSpecification.Packed

#print axioms HaltingLCS.NativeHaltingLCSSpecification.Packed.unamplifiedCompiler_repeated_half
