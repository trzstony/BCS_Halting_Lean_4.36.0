import NativeFinitePresentationModel
import NativeRuntimePresentationPositive

/-! The finite support of the actual weighted output is its generator
alphabet. This is an interpretation of the serialized output rather
than a different producer or a new word distribution. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5000
namespace HaltingLCS.NativeHaltingLCSSpecification

open Papers.LowTotalDegree.BCSHalting Matrix
open HaltingGroupWitness (value)
open SlofstraSixRows (hsDistance)
open HaltingLCSCodeNamedPresentation (freeWord freeWord_eval)
open NativeBasisParametricJoint (value_eq_cvy_eval)
open NativeActualRootPackets (RawInput)
open NativeFinitePresentationAlphabet (Alphabet liftRows liftMarker finite_assignment finite_defect)
open scoped BigOperators

noncomputable section
variable {nq ns : ℕ}
variable {eq : BinaryPairedPrefix.States ≃ Fin nq}
variable {es : BinaryUniversalPrefix.Tape ≃ Fin ns}
variable (p : RawInput)

local notation "X" => outputData eq es p

def finiteRelators : Set (FreeGroup (Alphabet X)) :=
  {r | ∃ w ∈ liftRows X, freeWord w.1 = r}

def finiteMarker : PresentedGroup (finiteRelators (eq := eq) (es := es) p) :=
  PresentedGroup.mk _ (freeWord (liftMarker X))

theorem finite_alphabet_quotient (C : RuntimeEvidence eq es p)
    (h : ((Denumerable.ofNat Nat.Partrec.Code p.1).eval p.2).Dom) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G)
      (f : PresentedGroup (finiteRelators (eq := eq) (es := es) p) →* G),
      Function.Surjective f ∧ f (finiteMarker (eq := eq) (es := es) p) ≠ 1 := by
  obtain ⟨G,hG,hF,φ,_,hφ⟩ := raw_presentation_finite_quotient C h
  let : Group G := hG
  let : Finite G := hF
  let u := fun a => φ (PresentedGroup.of a)
  have hEval (w : NativeCodeWeightedJoin.Word NativeCodeScopedTags.Name) :
      value u w = φ (PresentedGroup.mk (rawGroupRelators (eq := eq) (es := es) p) (freeWord w)) := by
    rw [value_eq_cvy_eval, ← freeWord_eval]
    exact (FreeGroup.lift_unique (φ.comp (PresentedGroup.mk _)) (fun _ => rfl)).symm
  have hr (r : NativeCodeWeightedJoin.WeightedRow NativeCodeScopedTags.Name) (hr : r ∈ X.1) :
      value u r.1 = 1 := by
    rw [hEval, PresentedGroup.one_of_mem]
    · exact map_one φ
    · exact ⟨r.1, List.mem_map_of_mem (f := Prod.fst) hr, rfl⟩
  have hm : value u X.2 ≠ 1 := (hEval X.2).symm ▸ hφ
  obtain ⟨hrows,hmark⟩ := finite_assignment X u hr hm
  let f := u ∘ (Subtype.val : Alphabet X → NativeCodeScopedTags.Name)
  have hkill (r : FreeGroup (Alphabet X)) (hr' : r ∈ finiteRelators (eq := eq) (es := es) p) :
      FreeGroup.lift f r = 1 := by
    obtain ⟨w,hw,rfl⟩ := hr'
    rw [freeWord_eval, ← value_eq_cvy_eval]
    exact hrows w hw
  let ψ : PresentedGroup (finiteRelators (eq := eq) (es := es) p) →* G :=
    PresentedGroup.toGroup hkill
  have hψ : ψ (finiteMarker (eq := eq) (es := es) p) ≠ 1 := by
    change FreeGroup.lift f (freeWord (liftMarker X)) ≠ 1
    rw [freeWord_eval, ← value_eq_cvy_eval]
    exact hmark
  have hFin : Finite ψ.range := Finite.of_injective Subtype.val Subtype.val_injective
  exact ⟨ψ.range,inferInstance,hFin,ψ.rangeRestrict,ψ.rangeRestrict_surjective,
    fun hh => hψ (congrArg Subtype.val hh)⟩

theorem uniform_finite_alphabet_defect :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (p : RawInput), ¬ ((Denumerable.ofNat Nat.Partrec.Code p.1).eval p.2).Dom →
      ∀ (_C : RuntimeEvidence eq es p)
        {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
        (u : Alphabet (outputData eq es p) → unitary (Matrix D D ℂ)),
        1/2 ≤ hsDistance (value u (liftMarker (outputData eq es p))) 1 →
        δ ≤ ∑ i : Fin (liftRows (outputData eq es p)).length,
          (NativeCodeWeightedJoin.value ((liftRows (outputData eq es p)).get i) : ℝ) *
            hsDistance (value u ((liftRows (outputData eq es p)).get i).1) 1 ^ 2 := by
  obtain ⟨δ,hδ,h⟩ := uniform_raw_occurrence_defect (eq := eq) (es := es)
  refine ⟨δ,hδ,?_⟩
  intro p hn C D _ _ _ u hu
  exact finite_defect (outputData eq es p) (h hn C) u hu

end
end HaltingLCS.NativeHaltingLCSSpecification

#print axioms HaltingLCS.NativeHaltingLCSSpecification.finite_alphabet_quotient
#print axioms HaltingLCS.NativeHaltingLCSSpecification.uniform_finite_alphabet_defect
