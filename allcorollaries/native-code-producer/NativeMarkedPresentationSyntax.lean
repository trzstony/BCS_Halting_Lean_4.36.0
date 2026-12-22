import NativeRuntimeFinitePresentation
namespace Papers.LowTotalDegree.BCSHalting.MarkedPresentationEndpoint
open HaltingGroupWitness (Word value)
open HaltingLCSCodeNamedPresentation (freeWord freeWord_eval)
open HaltingLCS.NativeBasisParametricJoint (value_eq_cvy_eval)
open SlofstraSixRows (hsDistance)
open BaseRestrictionGap (U)
noncomputable section
/-- The exact finite list, interpreted as relators in the ordinary free group. -/
def relatorSet {I : Type} (L : List (Word I)) : Set (FreeGroup I) :=
  {r | ∃ w ∈ L, freeWord w = r}

abbrev Presentation {I : Type} (L : List (Word I)) := PresentedGroup (relatorSet L)

def marked {I : Type} (L : List (Word I)) (w : Word I) : Presentation L :=
  PresentedGroup.mk (relatorSet L) (freeWord w)

def FiniteQuotient {I : Type} (L : List (Word I)) (w : Word I) : Prop :=
  ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (φ : Presentation L →* Q),
    Function.Surjective φ ∧ φ (marked L w) ≠ 1

def TracialObstruction {I : Type} (L : List (Word I)) (w : Word I) (d : ℚ) : Prop :=
  ∀ {m : Type} [Fintype m] [DecidableEq m] [Nonempty m] (f : I → U m),
    (∀ v ∈ L, hsDistance (value f v) 1 ≤ (d : ℝ)) →
    hsDistance (value f w) 1 < (1 : ℝ) / 2

theorem quotient_of_assignment {I Q : Type} [Group Q] [Finite Q]
    (L : List (Word I)) (w : Word I) (f : I → Q)
    (hL : ∀ v ∈ L, value f v = 1) (hw : value f w ≠ 1) : FiniteQuotient L w := by
  have hR : ∀ r ∈ relatorSet L, FreeGroup.lift f r = 1 := by
    rintro _ ⟨v, hv, rfl⟩
    rw [freeWord_eval, ← value_eq_cvy_eval]
    exact hL v hv
  let φ : Presentation L →* Q := PresentedGroup.toGroup hR
  refine ⟨φ.range, inferInstance, inferInstance, φ.rangeRestrict,
    φ.rangeRestrict_surjective, ?_⟩
  intro he
  apply hw
  rw [value_eq_cvy_eval, ← freeWord_eval]
  exact congrArg Subtype.val he

theorem quotient_evaluates {I Q : Type} [Group Q] (L : List (Word I))
    (φ : Presentation L →* Q) (w : Word I) :
    value (fun i => φ (PresentedGroup.of i)) w = φ (marked L w) := by
  rw [value_eq_cvy_eval, ← freeWord_eval]
  exact (FreeGroup.lift_unique (φ.comp (PresentedGroup.mk (relatorSet L))) (fun _ => rfl)).symm


end
end Papers.LowTotalDegree.BCSHalting.MarkedPresentationEndpoint
