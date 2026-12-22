import NativeExplicitTableHalting

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 500000

namespace HaltingLCS.NativeExplicitTablePresentation

open Matrix Turing.MultiTapeTM ComputableInPolyTime
open Turing.MultiTapeTM.Universal (Desc)
open NativeTableSerializationPrimrec (eDesc)
open NativeExplicitTableHalting (rawTable rawTable_halts rawTable_polytime)
open NativeHaltingLCSSpecification
open Papers.LowTotalDegree.BCSHalting
open HaltingGroupWitness (value)
open HaltingLCSCodeNamedPresentation (realExpect)
open SlofstraSixRows (hsDistance)
open NativeFinitePresentationAlphabet (Alphabet supportNames liftRows liftMarker)
open NativeCodeScopedTags (encName)

noncomputable section

local notation "eqS" => Fintype.equivFin BinaryPairedPrefix.States
local notation "eqA" => Fintype.equivFin BinaryUniversalPrefix.Tape

theorem weighted_presentation_for_explicit_tables :
    ComputableInPolyTime
      (fun p : Desc × List Bool =>
        (supportNames (outputData eqS eqA (rawTable p)), outputData eqS eqA (rawTable p)))
      (encPair eDesc encBits) (encPair (encList encName) NativeCodeJoinedEmitter.encOutput) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : Desc × List Bool,
      let X := outputData eqS eqA (rawTable p)
      let ν := finiteWeightedLaw (verifiedEvidence (rawTable p))
      CVY.Weighted.HasRationalMass ν ∧
      (∀ w, w ∈ ν.support ↔ w ∈ (liftRows X).map Prod.fst) ∧
      (∀ w ∈ ν.support, w.length ≤ 5) ∧
      (∃ a : Alphabet X, liftMarker X = [(a,false)]) ∧
      ((p.1.eval (p.2.map Bool.toNat)).Dom → ∃ (G : Type) (_ : Group G) (_ : Finite G)
        (f : PresentedGroup (finiteRelators (eq := eqS) (es := eqA) (rawTable p)) →* G),
        Function.Surjective f ∧ f (finiteMarker (eq := eqS) (es := eqA) (rawTable p)) ≠ 1) ∧
      (¬ (p.1.eval (p.2.map Bool.toNat)).Dom → ∀ {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
        (u : Alphabet X → unitary (Matrix D D ℂ)),
        1/2 ≤ hsDistance (value u (liftMarker X)) 1 →
        δ ≤ realExpect ν (fun w => hsDistance (value u w) 1 ^ 2)) := by
  obtain ⟨hc, δ, hδ, hp⟩ := weighted_presentation_verified
  refine ⟨hc.comp rawTable_polytime, δ, hδ, fun p => ?_⟩
  simpa only [rawTable_halts] using hp (rawTable p)

end
end HaltingLCS.NativeExplicitTablePresentation

#print axioms HaltingLCS.NativeExplicitTablePresentation.weighted_presentation_for_explicit_tables
