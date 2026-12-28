import NativeRevisionGroupSplit
import Mathlib.GroupTheory.PresentedGroup

namespace HaltingLCS.NativeRevisionGroupSplit

def relators {I : Type} (R : List (Word I)) : Set (FreeGroup I) :=
  {r | ∃ w ∈ R, ev FreeGroup.of w = r}

def mark {I : Type} (R : List (Word I)) (m : Word I) : PresentedGroup (relators R) :=
  PresentedGroup.mk (relators R) (ev FreeGroup.of m)

def finiteQuotient {I : Type} (R : List (Word I)) (m : Word I) : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Finite G)
    (f : PresentedGroup (relators R) →* G), Function.Surjective f ∧ f (mark R m) ≠ 1

theorem ev_hom {I G H : Type} [Group G] [Group H] (f : G →* H) (u : I → G) (w : Word I) :
    f (ev u w) = ev (f ∘ u) w := by
  induction w with
  | nil => simp [ev]
  | cons l w ih =>
    simp only [ev, map_mul, ih]
    congr 1
    unfold letter
    split <;> simp

theorem assignment_quotient {I G : Type} [Group G] [Finite G] (R : List (Word I))
    (m : Word I) (u : I → G) (h : ∀ w ∈ R, ev u w = 1) (hm : ev u m ≠ 1) :
    finiteQuotient R m := by
  have hrels : ∀ r ∈ relators R, FreeGroup.lift u r = 1 := by
    rintro r ⟨w,hw,rfl⟩
    rw [ev_hom]
    simpa [Function.comp_def] using h w hw
  let f : PresentedGroup (relators R) →* G := PresentedGroup.toGroup hrels
  refine ⟨f.range, inferInstance, inferInstance, f.rangeRestrict, f.rangeRestrict_surjective, ?_⟩
  intro he
  apply hm
  have hval := congrArg Subtype.val he
  change f (mark R m) = 1 at hval
  change f (PresentedGroup.mk (relators R) (ev FreeGroup.of m)) = 1 at hval
  have he' := ev_hom (f.comp (PresentedGroup.mk (relators R))) FreeGroup.of m
  change f (PresentedGroup.mk (relators R) (ev FreeGroup.of m)) = _ at he'
  rw [hval] at he'
  have eqU : ((f.comp (PresentedGroup.mk (relators R))) ∘ FreeGroup.of) = u := by
    funext i
    exact PresentedGroup.toGroup.of hrels
  rw [eqU] at he'
  exact he'.symm

theorem quotient_assignment {I G : Type} [Group G] (R : List (Word I))
    (m : Word I) (f : PresentedGroup (relators R) →* G)
    (hm : f (mark R m) ≠ 1) :
    (∀ w ∈ R, ev (fun i => f (PresentedGroup.of i)) w = 1) ∧
      ev (fun i => f (PresentedGroup.of i)) m ≠ 1 := by
  have h (w : Word I) : ev (fun i => f (PresentedGroup.of i)) w =
      f (mark R w) := by
    exact (ev_hom (f.comp (PresentedGroup.mk (relators R))) FreeGroup.of w).symm
  refine ⟨?_, ?_⟩
  · intro w hw
    rw [h,mark,PresentedGroup.one_of_mem,map_one]
    exact ⟨w,hw,rfl⟩
  · rwa [h]

theorem finiteQuotient_split_iff {I : Type} (R : List (Word I)) (m : Word I) :
    finiteQuotient R m ↔ finiteQuotient (allRows R) (lift m) := by
  constructor
  · rintro ⟨G,hG,hF,f,_,hm⟩
    let : Group G := hG
    let : Finite G := hF
    obtain ⟨h,hm⟩ := quotient_assignment R m f hm
    obtain ⟨u,hu,hmu⟩ := (extension_iff R m).mp ⟨_,h,hm⟩
    exact assignment_quotient _ _ u hu hmu
  · rintro ⟨G,hG,hF,f,_,hm⟩
    let : Group G := hG
    let : Finite G := hF
    obtain ⟨h,hm⟩ := quotient_assignment _ _ f hm
    obtain ⟨u,hu,hmu⟩ := (extension_iff R m).mpr ⟨_,h,hm⟩
    exact assignment_quotient _ _ u hu hmu

#print axioms finiteQuotient_split_iff
end HaltingLCS.NativeRevisionGroupSplit
