import GadgetSignedCompiler

/-! The executable need not materialize the enormous finite template library.
The finite lookup table certifies machine time; its evaluation agrees with
computing just the exact requested gadget template, including on malformed
out-of-bound inputs. -/
set_option autoImplicit false

namespace HaltingLCS.NativeLocalTemplates

open Turing.MultiTapeTM ComputableInPolyTime

theorem patterns_iff {n L : ℕ} (p : List ℕ) :
    p ∈ patterns n L ↔ p.length ≤ L ∧ ∀ i ∈ p, i < n := by
  refine ⟨?_, fun h => mem_patterns h.1 h.2⟩
  induction L generalizing p with
  | zero =>
    simp only [patterns, List.mem_singleton]
    rintro rfl
    simp
  | succ L ih =>
    simp only [patterns, List.mem_cons, List.mem_flatMap, List.mem_range, List.mem_map]
    rintro (rfl | ⟨k,hk,q,hq,rfl⟩)
    · simp
    · obtain ⟨hl,hr⟩ := ih q hq
      refine ⟨Nat.succ_le_succ hl, ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hk
      · exact hr j hj

private theorem missingTemplate (p : List ℕ) (lp : List (List ℕ)) (h : p ∉ lp) :
    evalLibrary (lp.map fun q => (wordKey q, templateRows q)) (wordKey p) = [] := by
  induction lp with
  | nil => rfl
  | cons q lp ih =>
    have hq : wordKey q ≠ wordKey p := fun he => h (by simp [wordKey_inj he])
    have hm : p ∉ lp := fun hm => h (by simp [hm])
    simpa only [List.map_cons, evalLibrary, hq, ite_false] using ih hm

theorem wordKeyCap_take (L : ℕ) (w : List ℕ) :
    wordKeyCap L w = wordKey (w.take L) := by
  induction L generalizing w with
  | zero => rfl
  | succ L ih =>
    cases w with
    | nil => rfl
    | cons x w => simp [wordKeyCap, wordKey, ih]

def rowsDirect (L : ℕ) (w : List ℕ) : List (Packet Ref) :=
  let p := (equalityPattern w).take L
  if p.all (· < L) then templateRows p else []

theorem rowsDirect_eq (L : ℕ) (w : List ℕ) :
    rowsDirect L w = evalLibrary (fixedLibrary L) (wordKeyCap L (equalityPattern w)) := by
  rw [wordKeyCap_take]
  unfold rowsDirect
  let p := (equalityPattern w).take L
  change (if p.all (fun i => decide (i < L)) then templateRows p else []) = _
  by_cases h : p.all (fun i => decide (i < L))
  · simp only [h, ite_true]
    exact (fixedLibrary_exact p L (by exact List.length_take_le L (equalityPattern w))
      (fun i hi => of_decide_eq_true (List.all_eq_true.mp h i hi))).symm
  · simp only [h]
    exact (missingTemplate p (patterns L L) (fun hm => h
      (List.all_eq_true.mpr (fun i hi => decide_eq_true (((patterns_iff p).mp hm).2 i hi))))).symm

def compilePlainDirect (L : ℕ) (x : PlainInput) : WeightedRows :=
  (x.1.zipIdx.flatMap fun y => renderWeighted 2 (rowsDirect L y.1.1) (y.2,y.1.1,y.1.2)) ++
    renderWeighted 4 (rowsDirect L x.2) (x.1.length,x.2,(1,1)) ++ markerWeighted

theorem compilePlainDirect_eq (L : ℕ) (x : PlainInput) :
    compilePlainDirect L x = compilePlain L x := by
  unfold compilePlainDirect compilePlain compileBounded preparePlain prepareSpecial
  rw [List.length_map, rowsDirect_eq]
  unfold runTable
  rw [List.zipIdx_map, List.flatMap_map]
  congr 2
  apply congrArg List.flatten
  apply List.map_congr_left
  intro y _
  rw [rowsDirect_eq]
  rfl

def compileSignedDirect (L : ℕ) (x : SignedInput) : WeightedRows :=
  compilePlainDirect L (splitInput x)

theorem compileSignedDirect_eq (L : ℕ) (x : SignedInput) :
    compileSignedDirect L x = compileSigned L x :=
  compilePlainDirect_eq L (splitInput x)

theorem compileSignedDirect_polytime (L : ℕ) :
    ComputableInPolyTime (compileSignedDirect L) encSignedInput encWeightedRows :=
  (compileSigned_polytime L).of_enc_eq fun x => congrArg encWeightedRows (compileSignedDirect_eq L x)

end HaltingLCS.NativeLocalTemplates
