import NativeHonestDualCatalogue
import NativeCodeScopedTagFidelity

/-! A tagged question and nonzero mask has a unique catalogue index.
No assumption on the honest answer table is needed for uniqueness. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 620000
namespace HaltingLCS.NativeHonestDualCatalogue

open HaltingLCS.NativeCodeFourierWords (Name Mask)
open Papers.LowTotalDegree.Tuple
open Cslib.BitString

def questionKey (q : Question) : Bool × ℕ := (q.2.2.1,q.2.2.2.1)

def namesAt (q : Question) : List Name :=
  (masks q).map (fun p => (q.2.2.1,q.2.2.2.1,p))

theorem namesAt_nodup (q : Question) : (namesAt q).Nodup := by
  have h : ((masks q)).Nodup := by
    unfold masks nativeBoundedEnumeration enumList
    exact ((nodup_enum _).map List.ofFn_injective).filter _
  exact h.map (fun _ _ he => congrArg (fun x : Name => x.2.2) he)

theorem namesAt_key (q : Question) (a : Name) (ha : a ∈ namesAt q) :
    (a.1,a.2.1) = questionKey q := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
  rfl

theorem catalogue_names (x : Request) : (produce x).1 = x.2.flatMap namesAt := by
  delta namesAt
  simp only [produce,ordered,List.map_flatMap,entries,List.map_map,Function.comp_def,entry]

theorem catalogue_nodup (x : Request) (h : (x.2.map questionKey).Nodup) :
    ((produce x).1).Nodup := by
  rw [catalogue_names]
  apply List.nodup_flatMap.2
  refine ⟨fun q _ => namesAt_nodup q,?_⟩
  simp only [List.Nodup,List.pairwise_map] at h
  apply h.imp
  intro a b hab
  change List.Disjoint (namesAt a) (namesAt b)
  intro t hta htb
  exact hab ((namesAt_key a t hta).symm.trans (namesAt_key b t htb))

theorem catalogue_mem (x : Request) (q : Question) (hq : q ∈ x.2)
    (hp : 2 ^ q.2.1 ≤ nativeLayoutFieldBudget q.1) (p : Mask)
    (hw : p.length = q.2.1) (hnz : p.any id = true) :
    (q.2.2.1,q.2.2.2.1,p) ∈ (produce x).1 := by
  rw [catalogue_names]
  exact List.mem_flatMap.mpr
    ⟨q,hq,List.mem_map.mpr ⟨p,(masks_mem q hp p).mpr ⟨hw,hnz⟩,rfl⟩⟩

end HaltingLCS.NativeHonestDualCatalogue

#print axioms HaltingLCS.NativeHonestDualCatalogue.catalogue_nodup
#print axioms HaltingLCS.NativeHonestDualCatalogue.catalogue_mem
