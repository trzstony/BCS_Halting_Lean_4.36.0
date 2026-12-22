import JointPresentation

set_option autoImplicit false
open scoped BigOperators

namespace HaltingLCS.LiteralTests
open Papers.LowTotalDegree.BCSHalting
open HaltingLCSExtendSplits HaltingLCSRootWords HaltingGroupWitness
open HaltingLCS.DetectingSupport
open CVYFullRelatorAveraging (occurrences)

noncomputable section
variable (T : Wang.TileSet) (r : ℕ) (hr : 4 < r) (mark : Finset (Fin T.length))

local instance : DecidableEq (Names T r hr) := Classical.decEq _
local instance : DecidableEq (PublicName (ExactRegistry T r hr mark)) := Classical.decEq _
local instance (q : Root r hr) : DecidableEq (Label T r hr mark q) := Classical.decEq _

theorem publicInterpret_injective : Function.Injective (publicInterpret (ExactRegistry T r hr mark)) := by
  intro x y h
  rcases x with g | ⟨q,j⟩ <;> rcases y with g' | ⟨q',j'⟩
  · exact congrArg Sum.inl (by injection h)
  · cases h
  · cases h
  · have hx : publicRoot T r hr mark q (registryIndex T r hr mark q j) = .inr ⟨q,j⟩ := by
      exact congrArg (fun j : Fin ((ExactRegistry T r hr mark).width q) =>
        (Sum.inr ⟨q,j⟩ : PublicName (ExactRegistry T r hr mark)))
        ((registryIndex T r hr mark q).symm_apply_apply j)
    have hy : publicRoot T r hr mark q' (registryIndex T r hr mark q' j') = .inr ⟨q',j'⟩ := by
      exact congrArg (fun j : Fin ((ExactRegistry T r hr mark).width q') =>
        (Sum.inr ⟨q',j⟩ : PublicName (ExactRegistry T r hr mark)))
        ((registryIndex T r hr mark q').symm_apply_apply j')
    rw [← hx, ← hy, publicRoot_interpret, publicRoot_interpret] at h
    obtain h := registryRoot_injective T r hr mark
      (a₁ := ⟨q,registryIndex T r hr mark q j⟩)
      (a₂ := ⟨q',registryIndex T r hr mark q' j'⟩) h
    exact hx.symm.trans ((congrArg (fun p : Σ q : Root r hr, Label T r hr mark q =>
      publicRoot T r hr mark p.1 p.2) h).trans hy)

theorem root_count_ambient {A : Type} [Ring A] [DecidableEq A] [DecidableEq (Name r hr A)]
    (q : Root r hr) (a : A) (w : Word (Name r hr A)) :
    occurrences (.root q.val.1 q.val.2 q.property a) w = occurrences a (pairOccurrences q w) := by
  classical
  unfold occurrences pairOccurrences
  rw [List.count_eq_countP, List.count_eq_countP, List.countP_map, List.countP_map, List.countP_filterMap]
  apply List.countP_congr
  intro x _
  rcases x with ⟨name,b⟩
  cases name with
  | binary g => simp [projectLetter, Function.comp_def]
  | root i j hij z =>
    by_cases h : (i,j) = q.val
    · have hi : i = q.val.1 := congrArg Prod.fst h
      have hj : j = q.val.2 := congrArg Prod.snd h
      simp [projectLetter, Function.comp_def, hi, hj, beq_iff_eq]
    · have hn : ¬(i = q.val.1 ∧ j = q.val.2) := fun hp => h (Prod.ext hp.1 hp.2)
      simp [projectLetter, Function.comp_def, h, beq_iff_eq, Name.root.injEq]
      intro hi hj
      exact (hn ⟨hi,hj⟩).elim

theorem actual_occurrence_count (s : ActualSeed T r hr) (q : Root r hr) (a : Label T r hr mark q) :
    occurrences (publicRoot T r hr mark q a) (actualLiteral T r hr mark s) =
      occurrences a (labelledOccurrences T r hr mark q s) := by
  classical
  let : BEq (PublicName (ExactRegistry T r hr mark)) := instBEqOfDecidableEq
  let : BEq (Label T r hr mark q) := instBEqOfDecidableEq
  have hmap := congrArg (List.map Prod.fst) (actualLiteral_interpret T r hr mark s)
  have hsrc : ((actualLiteral T r hr mark s).map Prod.fst).map
      (publicInterpret (ExactRegistry T r hr mark)) = (wordFor T r hr s).map Prod.fst := by
    rw [← hmap, rename, List.map_map, List.map_map]
    rfl
  have htarget : ((labelledOccurrences T r hr mark q s).map Prod.fst).map Subtype.val =
      (pairOccurrences q (wordFor T r hr s)).map Prod.fst := by
    unfold labelledOccurrences
    rw [List.map_map, List.map_map]
    exact List.attach_map_val (f := Prod.fst)
  unfold occurrences
  calc
    _ = ((wordFor T r hr s).map Prod.fst).count (registryRoot T r hr mark q a) := by
      rw [← hsrc, ← publicRoot_interpret]
      exact (List.count_map_of_injective _ _ (publicInterpret_injective T r hr mark) _).symm
    _ = ((pairOccurrences q (wordFor T r hr s)).map Prod.fst).count a.val :=
      root_count_ambient (r := r) (hr := hr) q a.val (wordFor T r hr s)
    _ = _ := by
      rw [← htarget]
      exact List.count_map_of_injective _ _ Subtype.val_injective _

end
end HaltingLCS.LiteralTests

#print axioms HaltingLCS.LiteralTests.actual_occurrence_count
