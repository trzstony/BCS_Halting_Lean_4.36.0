import NativeRuntimeToHaltingLCS
import NativeChartGameConsequences

/-! Positive and structural facts of the emitted weighted presentation.
The finite witness kills each actual relator occurrence. -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5000
namespace HaltingLCS.NativeHaltingLCSSpecification

open Papers.LowTotalDegree.BCSHalting Turing.MultiTapeTM ComputableInPolyTime
open HaltingGroupWitness (value)
open HaltingLCSCodeNamedPresentation (freeWord freeWord_eval)
open NativeBasisParametricJoint
open NativeActualRootPackets (RawInput encRaw halts_iff_periodic fromPaired_polytime)
open NativeLiteralFiveEmission (manuscriptRank manuscriptRank_gt)
open NativeCodeScopedTags (Name)

noncomputable section

variable {nq ns : ℕ}
variable {eq : BinaryPairedPrefix.States ≃ Fin nq}
variable {es : BinaryUniversalPrefix.Tape ≃ Fin ns}

theorem weighted_output_polytime :
    ComputableInPolyTime (outputData eq es) encRaw NativeCodeJoinedEmitter.encOutput :=
  fromPaired_polytime eq es NativeKernelCompletePacketRuntime.packets_polytime
    NativeCompleteHonestCatalogue.catalogue_polytime

def rawRelators (p : RawInput) : List (NativeCodeWeightedJoin.Word Name) :=
  (outputData eq es p).1.map Prod.fst

theorem raw_relators_short {p : RawInput} (C : RuntimeEvidence eq es p)
    (w : NativeCodeWeightedJoin.Word Name) (hw : w ∈ rawRelators (eq := eq) (es := es) p) :
    w.length ≤ 5 := by
  unfold rawRelators at hw
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hw
  exact C.listLaw.length_le hz

theorem raw_occurrence_fullSupport {p : RawInput} (C : RuntimeEvidence eq es p) :
    ((outputData eq es p).1.map NativeCodeWeightedJoin.value).sum = 1 ∧
      ∀ z ∈ (outputData eq es p).1, 0 < NativeCodeWeightedJoin.value z :=
  ⟨C.listLaw.mass_total,C.listLaw.positive⟩

theorem raw_marker_generator {p : RawInput} (C : RuntimeEvidence eq es p) :
    ∃ a : Name, (outputData eq es p).2 = [(a,false)] := by
  rw [← C.marker]
  exact ⟨_,rfl⟩

def rawGroupRelators (p : RawInput) : Set (FreeGroup Name) :=
  {r | ∃ w ∈ rawRelators (eq := eq) (es := es) p, freeWord w = r}

def rawGroupMarker (p : RawInput) : PresentedGroup (rawGroupRelators (eq := eq) (es := es) p) :=
  PresentedGroup.mk _ (freeWord (outputData eq es p).2)

private theorem extend_assignment {A B G : Type} [Group G]
    (e : A ↪ B) (u : A → G) : ∃ f : B → G, f ∘ e = u := by
  classical
  let f : B → G := fun b => if hb : ∃ a, e a = b then u hb.choose else 1
  refine ⟨f,?_⟩
  funext a
  have ha : ∃ z, e z = e a := ⟨a,rfl⟩
  change (if hb : ∃ z, e z = e a then u hb.choose else 1) = u a
  exact (dite_eq_left ha).trans (congrArg u (e.injective ha.choose_spec))

theorem raw_presentation_finite_quotient {p : RawInput} (C : RuntimeEvidence eq es p)
    (h : ((Denumerable.ofNat Nat.Partrec.Code p.1).eval p.2).Dom) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G)
      (f : PresentedGroup (rawGroupRelators (eq := eq) (es := es) p) →* G),
      Function.Surjective f ∧ f (rawGroupMarker (eq := eq) (es := es) p) ≠ 1 := by
  classical
  obtain ⟨G,hG,hF,u,hWords,hMark⟩ := nativeFiniteModel_of_periodic C.law
    ((halts_iff_periodic eq es p).mp h)
  let : Group G := hG
  let : Finite G := hF
  obtain ⟨f,hf⟩ := extend_assignment C.encode u
  have hKill (r : FreeGroup Name) (hr : r ∈ rawGroupRelators (eq := eq) (es := es) p) :
      FreeGroup.lift f r = 1 := by
    obtain ⟨w,hw,rfl⟩ := hr
    unfold rawRelators at hw
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hw
    obtain ⟨t,ht⟩ := C.listLaw.covered z hz
    change rename C.encode (jointWord C.law.registry C.law.bases C.law.literal t) = z.1 at ht
    rw [freeWord_eval, ← value_eq_cvy_eval, ← ht,value_rename_joint,hf]
    exact hWords t
  let π : PresentedGroup (rawGroupRelators (eq := eq) (es := es) p) →* G :=
    PresentedGroup.toGroup hKill
  have hπ : π (rawGroupMarker (eq := eq) (es := es) p) ≠ 1 := by
    change FreeGroup.lift f (freeWord (outputData eq es p).2) ≠ 1
    have he : rename C.encode (nativeMarker C.law) = (outputData eq es p).2 :=
      C.marker
    rw [freeWord_eval, ← value_eq_cvy_eval, ← he,value_rename_joint,hf]
    exact hMark
  have hFin : Finite π.range := Finite.of_injective Subtype.val Subtype.val_injective
  exact ⟨π.range,inferInstance,hFin,π.rangeRestrict,π.rangeRestrict_surjective,
    fun hq => hπ (congrArg Subtype.val hq)⟩

end
end HaltingLCS.NativeHaltingLCSSpecification

#print axioms HaltingLCS.NativeHaltingLCSSpecification.weighted_output_polytime
#print axioms HaltingLCS.NativeHaltingLCSSpecification.raw_presentation_finite_quotient
#print axioms HaltingLCS.NativeHaltingLCSSpecification.raw_occurrence_fullSupport
#print axioms HaltingLCS.NativeHaltingLCSSpecification.raw_marker_generator
