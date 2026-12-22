import NativeWeightedConversionInput
import Papers.LowTotalDegree.BCSHalting.HaltingLCSCodeNamedPresentation

set_option autoImplicit false
namespace HaltingLCS.NativeWeightedConversion

open NativeFinitePresentationAlphabet (Alphabet)
open Papers.LowTotalDegree.BCSHalting
open HaltingGroupWitness (value)
open HaltingLCSCodeNamedPresentation (freeWord freeWord_eval)

def definingRelators (z : Input) : Set (FreeGroup (Alphabet z)) :=
  Set.range fun i => freeWord (rel z i)

def designated (z : Input) : PresentedGroup (definingRelators z) :=
  PresentedGroup.mk _ (freeWord (marker z))

def DetectingQuotient (z : Input) : Prop :=
  ∃ (Q : Type) (_ : Group Q) (_ : Finite Q)
    (φ : PresentedGroup (definingRelators z) →* Q),
    Function.Surjective φ ∧ φ (designated z) ≠ 1

theorem finiteWitness_of_quotient {z : Input} (h : DetectingQuotient z) :
    FiniteWitness z := by
  obtain ⟨Q,hG,hF,φ,_,hφ⟩ := h
  let _ : Group Q := hG
  let _ : Finite Q := hF
  let f : Alphabet z → Q := fun a => φ (PresentedGroup.of a)
  have he (w : NativeCodeWeightedJoin.Word (Alphabet z)) :
      value f w = φ (PresentedGroup.mk _ (freeWord w)) := by
    change CVYFullWordWalk.eval f w = _
    rw [← freeWord_eval]
    exact (FreeGroup.lift_unique (φ.comp (PresentedGroup.mk _)) (fun _ => rfl)).symm
  refine ⟨Q,hG,hF,f,?_,?_⟩
  · intro i
    rw [he, PresentedGroup.one_of_mem]
    · exact map_one φ
    · exact ⟨i,rfl⟩
  · exact (he (marker z)).symm ▸ hφ

end HaltingLCS.NativeWeightedConversion

#print axioms HaltingLCS.NativeWeightedConversion.finiteWitness_of_quotient
