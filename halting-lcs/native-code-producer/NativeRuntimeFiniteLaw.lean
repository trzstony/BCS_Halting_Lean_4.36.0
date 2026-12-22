import NativeRuntimeFinitePresentation
import NativeOccurrenceRationalLaw
import NativePresentationSupportComplexity

/-! The rational full-support relator law of the finite weighted
presentation, tied to the exact emitted row occurrences. -/
set_option autoImplicit false
set_option maxHeartbeats 330000
set_option maxRecDepth 4500
namespace HaltingLCS.NativeHaltingLCSSpecification

open Papers.LowTotalDegree.BCSHalting Matrix
open HaltingGroupWitness (value)
open HaltingLCSCodeNamedPresentation (realExpect)
open SlofstraSixRows (hsDistance)
open NativeActualRootPackets (RawInput)
open NativeFinitePresentationAlphabet (Alphabet liftRows liftMarker liftRows_restore liftRows_length)
open NativeOccurrenceRationalLaw (FullMass wordLaw wordLaw_rational wordLaw_support wordLaw_expectation)
open scoped BigOperators

noncomputable section
variable {nq ns : ℕ}
variable {eq : BinaryPairedPrefix.States ≃ Fin nq}
variable {es : BinaryUniversalPrefix.Tape ≃ Fin ns}
variable {p : RawInput}

local notation "X" => outputData eq es p
local notation "V" => NativeCodeWeightedJoin.value

theorem finiteWeightedMass (C : RuntimeEvidence eq es p) : FullMass (liftRows X) := by
  obtain ⟨hTotal,hPos⟩ := raw_occurrence_fullSupport C
  have h := congrArg (List.map V) (liftRows_restore X)
  change ((NativeCodeWeightedJoin.renameRows Subtype.val (liftRows X)).map V) = _ at h
  simp only [NativeCodeWeightedJoin.renameRows,List.map_map] at h
  change (liftRows X).map V = (X.1.map V) at h
  refine ⟨(congrArg List.sum h).trans hTotal,?_⟩
  intro r hr
  have hraw : NativeCodeWeightedJoin.renameRow Subtype.val r ∈ X.1 := by
    rw [← liftRows_restore X]
    exact List.mem_map_of_mem (f := NativeCodeWeightedJoin.renameRow Subtype.val) hr
  exact hPos _ hraw

def finiteWeightedLaw (C : RuntimeEvidence eq es p) :
    PMF (NativeCodeWeightedJoin.Word (Alphabet X)) :=
  wordLaw (liftRows X) (finiteWeightedMass C)

theorem finiteWeightedLaw_is_rational (C : RuntimeEvidence eq es p) :
    CVY.Weighted.HasRationalMass (finiteWeightedLaw C) :=
  wordLaw_rational _ _

theorem finiteWeightedLaw_support (C : RuntimeEvidence eq es p)
    (w : NativeCodeWeightedJoin.Word (Alphabet X)) :
    w ∈ (finiteWeightedLaw C).support ↔ w ∈ (liftRows X).map Prod.fst :=
  wordLaw_support _ _ w

theorem finite_relators_short (C : RuntimeEvidence eq es p)
    (w : NativeCodeWeightedJoin.Word (Alphabet X))
    (hw : w ∈ (finiteWeightedLaw C).support) : w.length ≤ 5 := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ((finiteWeightedLaw_support C w).mp hw)
  have hraw : NativeCodeWeightedJoin.renameRow Subtype.val r ∈ X.1 := by
    rw [← liftRows_restore X]
    exact List.mem_map_of_mem (f := NativeCodeWeightedJoin.renameRow Subtype.val) hr
  have hs := C.listLaw.length_le hraw
  change (r.1.map _).length ≤ 5 at hs
  rwa [List.length_map] at hs

theorem finite_marker_generator (C : RuntimeEvidence eq es p) :
    ∃ a : Alphabet X, liftMarker X = [(a,false)] := by
  obtain ⟨b,hb⟩ := raw_marker_generator C
  have h : NativeCodeWeightedJoin.renameWord Subtype.val (liftMarker X) = [(b,false)] :=
    (NativeFinitePresentationAlphabet.liftMarker_restore X).trans hb
  generalize hz : liftMarker X = z at h ⊢
  cases z with
  | nil => simp [NativeCodeWeightedJoin.renameWord] at h
  | cons c zs =>
    rcases c with ⟨a,v⟩
    cases zs with
    | nil =>
      change [(a.val,v)] = [(b,false)] at h
      exact ⟨a,congrArg (fun b' : Bool => [(a,b')]) (congrArg Prod.snd (List.cons.inj h).1)⟩
    | cons d zs =>
      simp [NativeCodeWeightedJoin.renameWord] at h

theorem uniform_finite_weighted_law_defect :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (p : RawInput), ¬ ((Denumerable.ofNat Nat.Partrec.Code p.1).eval p.2).Dom →
      ∀ (C : RuntimeEvidence eq es p)
        {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
        (u : Alphabet (outputData eq es p) → unitary (Matrix D D ℂ)),
        1/2 ≤ hsDistance (value u (liftMarker (outputData eq es p))) 1 →
        δ ≤ realExpect (finiteWeightedLaw C) (fun w => hsDistance (value u w) 1 ^ 2) := by
  obtain ⟨δ,hδ,h⟩ := uniform_finite_alphabet_defect (eq := eq) (es := es)
  refine ⟨δ,hδ,?_⟩
  intro p hn C D _ _ _ u hu
  exact (h p hn C u hu).trans_eq
    (wordLaw_expectation _ _ (fun w => hsDistance (value u w) 1 ^ 2)).symm

end
end HaltingLCS.NativeHaltingLCSSpecification

#print axioms HaltingLCS.NativeHaltingLCSSpecification.finiteWeightedLaw_is_rational
#print axioms HaltingLCS.NativeHaltingLCSSpecification.finiteWeightedLaw_support
#print axioms HaltingLCS.NativeHaltingLCSSpecification.uniform_finite_weighted_law_defect

#print axioms HaltingLCS.NativeHaltingLCSSpecification.finite_relators_short
#print axioms HaltingLCS.NativeHaltingLCSSpecification.finite_marker_generator
