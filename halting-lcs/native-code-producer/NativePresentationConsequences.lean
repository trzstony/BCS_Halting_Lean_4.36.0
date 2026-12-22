import NativeChartGameConsequences

/-! The occurrence-preserving weighted presentation has a genuine finite
quotient on positive inputs, and one uniform normalized mean-square
defect bound on negative inputs. The runtime wrapper must obtain its
occurrence packet from the checked generated list. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option linter.unusedSectionVars false
namespace HaltingLCS.NativeBasisParametricJoint

open Matrix Papers.LowTotalDegree.BCSHalting HaltingGroupWitness
open HaltingLCS.NormalizedTiling HaltingLCS.DetectingSupport HaltingLCS.DesignatedCorner
open HaltingLCSCodeNamedPresentation (freeWord freeWord_eval)
open SlofstraSixRows (hsDistance)
open scoped BigOperators Matrix.Norms.Frobenius

noncomputable section

variable {T : Wang.TileSet} {r : ℕ} {hr : 4 < r} {marks : Finset (Fin T.length)}
variable (A : NativeLiteralLaw T r hr marks) (P : NativeOccurrencePacket A)

def nativeGroupRelators : Set (FreeGroup (JointName A.registry)) :=
  Set.range (freeWord ∘ nativePresentationWord A P)

def nativeMarkedElement : PresentedGroup (nativeGroupRelators A P) :=
  PresentedGroup.mk _ (freeWord (nativeMarker A))

theorem finite_quotient_native_of_periodic (h : HasDesignatedPeriodicTiling T marks) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G)
      (q : PresentedGroup (nativeGroupRelators A P) →* G),
      Function.Surjective q ∧ q (nativeMarkedElement A P) ≠ 1 := by
  obtain ⟨G,hG,hF,u,hWord,hMark⟩ := nativeFiniteModel_of_periodic A h
  let : Group G := hG
  let : Finite G := hF
  have hKill (w : FreeGroup (JointName A.registry)) (hw : w ∈ nativeGroupRelators A P) :
      FreeGroup.lift u w = 1 := by
    obtain ⟨i,rfl⟩ := hw
    obtain ⟨z,hz⟩ := (P.relator i).property
    change FreeGroup.lift u (freeWord (P.relator i).val) = 1
    rw [← hz,freeWord_eval,← value_eq_cvy_eval]
    exact hWord z
  let q : PresentedGroup (nativeGroupRelators A P) →* G := PresentedGroup.toGroup hKill
  have hq : q (nativeMarkedElement A P) ≠ 1 := by
    change FreeGroup.lift u (freeWord (nativeMarker A)) ≠ 1
    rw [freeWord_eval,← value_eq_cvy_eval]
    exact hMark
  have hf : Finite q.range := Finite.of_injective Subtype.val Subtype.val_injective
  refine ⟨q.range,inferInstance,hf,q.rangeRestrict,q.rangeRestrict_surjective,?_⟩
  exact fun e => hq (congrArg Subtype.val e)

theorem uniform_native_occurrence_defect (hRank : 10^(12 : ℕ) ≤ r)
    (hPeriodic : RoundedPeriodicTransfer r hr) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {T : Wang.TileSet} {marks : Finset (Fin T.length)}, ¬ HasDesignatedPeriodicTiling T marks →
      ∀ (A : NativeLiteralLaw T r hr marks) (P : NativeOccurrencePacket A)
        {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
        (u : JointName A.registry → unitary (Matrix D D ℂ)),
        1/2 ≤ hsDistance (value u (nativeMarker A)) 1 →
        δ ≤ ∑ i : Fin P.count, (nativePresentationWeight A P i : ℝ) *
          hsDistance (value u (nativePresentationWord A P i)) 1 ^ 2 := by
  obtain ⟨δ,hδ,hSep⟩ := uniform_native_separation hRank hPeriodic
  refine ⟨δ,hδ,?_⟩
  intro T marks hn A P D _ _ _ u hu
  rw [nativeMarker_value] at hu
  rw [← native_jointMean_as_squared_relators A P]
  let b := bodyFromNativeAssignment A u hu
  rw [← bodyFromNativeAssignment_defect A u hu]
  exact hSep ⟨T,marks,hn,b⟩

end
end HaltingLCS.NativeBasisParametricJoint

#print axioms HaltingLCS.NativeBasisParametricJoint.finite_quotient_native_of_periodic
#print axioms HaltingLCS.NativeBasisParametricJoint.uniform_native_occurrence_defect
