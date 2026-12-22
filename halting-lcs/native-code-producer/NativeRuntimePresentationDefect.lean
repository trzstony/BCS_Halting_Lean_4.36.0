import NativeRuntimeToHaltingLCS
import NativePresentationConsequences

/-! The mean defect bound on the actual emitted occurrence list. It is
transferred occurrence-by-occurrence without merging duplicate relators
or renormalizing weights. -/
set_option autoImplicit false
set_option maxHeartbeats 320000
namespace HaltingLCS.NativeHaltingLCSSpecification

open Matrix Papers.LowTotalDegree.BCSHalting
open HaltingGroupWitness (value)
open SlofstraSixRows (hsDistance)
open NativeBasisParametricJoint
open NativeActualRootPackets (RawInput halts_iff_periodic)
open NativeCodeScopedTags (Name)
open NativeLiteralFiveEmission (manuscriptRank manuscriptRank_gt)
open scoped BigOperators

noncomputable section

variable {nq ns : ℕ}
variable {eq : BinaryPairedPrefix.States ≃ Fin nq}
variable {es : BinaryUniversalPrefix.Tape ≃ Fin ns}

theorem raw_occurrence_defect_transfer {p : RawInput} (C : RuntimeEvidence eq es p)
    {δ : ℝ} {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    (u : Name → unitary (Matrix D D ℂ))
    (h : δ ≤ ∑ i : Fin (evidencePacket C).count,
      (nativePresentationWeight C.law (evidencePacket C) i : ℝ) *
        hsDistance (value (u ∘ C.encode) (nativePresentationWord C.law (evidencePacket C) i)) 1 ^ 2) :
    δ ≤ ∑ i : Fin (outputData eq es p).1.length,
      (NativeCodeWeightedJoin.value ((outputData eq es p).1.get i) : ℝ) *
        hsDistance (value u ((outputData eq es p).1.get i).1) 1 ^ 2 := by
  let r := (outputData eq es p).1
  let P := evidencePacket C
  let E : Fin P.count ≃ Fin r.length :=
    finCongr (numericPacket_count C.law C.encode r C.listLaw)
  refine h.trans_eq (Fintype.sum_equiv E _ _ ?_)
  intro i
  obtain ⟨hw,hm⟩ := numericPacket_at C.law C.encode r C.listLaw i
  change nativePresentationWeight C.law P i = NativeCodeWeightedJoin.value (r.get (E i)) at hm
  change rename C.encode (nativePresentationWord C.law P i) = (r.get (E i)).1 at hw
  change (nativePresentationWeight C.law P i : ℝ) *
    hsDistance (value (u ∘ C.encode) (nativePresentationWord C.law P i)) 1 ^ 2 =
    (NativeCodeWeightedJoin.value (r.get (E i)) : ℝ) *
    hsDistance (value u (r.get (E i)).1) 1 ^ 2
  rw [hm, ← hw, value_rename_joint]

theorem uniform_raw_occurrence_defect :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {p : RawInput}, ¬ ((Denumerable.ofNat Nat.Partrec.Code p.1).eval p.2).Dom →
      ∀ (_C : RuntimeEvidence eq es p)
        {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
        (u : Name → unitary (Matrix D D ℂ)),
        1/2 ≤ hsDistance (value u (outputData eq es p).2) 1 →
        δ ≤ ∑ i : Fin (outputData eq es p).1.length,
          (NativeCodeWeightedJoin.value ((outputData eq es p).1.get i) : ℝ) *
            hsDistance (value u ((outputData eq es p).1.get i).1) 1 ^ 2 := by
  obtain ⟨δ,hδ,hSep⟩ := uniform_native_occurrence_defect
    (show 10^(12 : ℕ) ≤ manuscriptRank from le_rfl)
    (actual_rounded_periodic_transfer manuscriptRank manuscriptRank_gt)
  refine ⟨δ,hδ,?_⟩
  intro p hn C D _ _ _ u hu
  have hMark : rename C.encode (nativeMarker C.law) = (outputData eq es p).2 :=
    C.marker
  rw [← hMark, value_rename_joint] at hu
  have hnp := fun hp => hn ((halts_iff_periodic eq es p).mpr hp)
  exact raw_occurrence_defect_transfer C u
    (hSep hnp C.law (evidencePacket C) (u ∘ C.encode) hu)

end
end HaltingLCS.NativeHaltingLCSSpecification

#print axioms HaltingLCS.NativeHaltingLCSSpecification.uniform_raw_occurrence_defect
