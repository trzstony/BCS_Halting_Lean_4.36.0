import NativeRuntimeFiniteLaw
import NativeHaltingLCSStatement

/-! Statement-level endpoint for the manuscript's weighted presentation
proposition. The evidence premise is the remaining proof that the exact
runtime producer implements the per-root test and completed word law. -/
set_option autoImplicit false
set_option maxHeartbeats 310000
set_option maxRecDepth 4200
namespace HaltingLCS.NativeHaltingLCSSpecification

open Matrix Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree.BCSHalting
open HaltingGroupWitness (value)
open HaltingLCSCodeNamedPresentation (realExpect)
open SlofstraSixRows (hsDistance)
open NativeActualRootPackets (RawInput encRaw)
open NativeFinitePresentationAlphabet (Alphabet supportNames liftRows liftMarker)
open NativeCodeScopedTags (encName)

noncomputable section

variable {nq ns : ℕ}
variable {eq : BinaryPairedPrefix.States ≃ Fin nq}
variable {es : BinaryUniversalPrefix.Tape ≃ Fin ns}

def WeightedPresentationSpec (evidence : ∀ p, RuntimeEvidence eq es p) : Prop :=
    ComputableInPolyTime (fun p => (supportNames (outputData eq es p),outputData eq es p))
      encRaw (encPair (encList encName) NativeCodeJoinedEmitter.encOutput) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : RawInput,
      let X := outputData eq es p
      let ν := finiteWeightedLaw (evidence p)
      CVY.Weighted.HasRationalMass ν ∧
      (∀ w, w ∈ ν.support ↔ w ∈ (liftRows X).map Prod.fst) ∧
      (∀ w ∈ ν.support, w.length ≤ 5) ∧
      (∃ a : Alphabet X, liftMarker X = [(a,false)]) ∧
      (halts p → ∃ (G : Type) (_ : Group G) (_ : Finite G)
        (f : PresentedGroup (finiteRelators (eq := eq) (es := es) p) →* G),
        Function.Surjective f ∧ f (finiteMarker (eq := eq) (es := es) p) ≠ 1) ∧
      (¬ halts p → ∀ {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
        (u : Alphabet X → unitary (Matrix D D ℂ)),
        1/2 ≤ hsDistance (value u (liftMarker X)) 1 →
        δ ≤ realExpect ν (fun w => hsDistance (value u w) 1 ^ 2))

theorem weighted_presentation_of_evidence (evidence : ∀ p, RuntimeEvidence eq es p) :
    WeightedPresentationSpec evidence := by
  obtain ⟨δ,hδ,hGap⟩ := uniform_finite_weighted_law_defect (eq := eq) (es := es)
  refine ⟨presentation_with_inventory_polytime,δ,hδ,?_⟩
  intro p
  let C := evidence p
  exact ⟨finiteWeightedLaw_is_rational C, finiteWeightedLaw_support C,
    finite_relators_short C, finite_marker_generator C, finite_alphabet_quotient p C,
    fun hn => hGap p hn C⟩

end
end HaltingLCS.NativeHaltingLCSSpecification

#print axioms HaltingLCS.NativeHaltingLCSSpecification.weighted_presentation_of_evidence
