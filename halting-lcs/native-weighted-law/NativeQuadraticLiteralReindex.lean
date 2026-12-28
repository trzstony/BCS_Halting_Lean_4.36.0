import NativeQuadraticPublicWire

section -- NativeParametricReindex

set_option autoImplicit false
set_option maxHeartbeats 530000
set_option maxRecDepth 2400

/-! Canonical semantic reindexing into a supplied pair registry. This
separates coverage of the native coefficient rows from choices of
literal-sampler basis and code coordinate equivalence. -/
namespace HaltingLCS.NativeQuadraticRowRegistry

open Papers.LowTotalDegree.BCSHalting HaltingGroupWitness
open HaltingLCS.LiteralTests (Root)
open HaltingLCS.NativeQuadraticAnalytic
open HaltingLCS.DetectingSupport
open HaltingLCSRootWords

noncomputable section

variable {T : Wang.TileSet} {r : ℕ} {hr : 4 < r}
variable (R : PairRegistry (A T) r hr) (B : Bases (A T) (actualRel T))

def Covers (w : Word (RawName (A := A T) r hr)) : Prop :=
  ∀ x ∈ w, ∃ y : PublicName R, publicInterpret R y = x.1

theorem cover_from_roots (w : Word (RawName (A := A T) r hr))
    (h : ∀ (q : Root r hr) (a : BinaryAlgebra (A T)) (s : Bool),
      (.root q.val.1 q.val.2 q.property a,s) ∈ w →
        ∃ j : Fin (R.width q), (R.label q j).val = a) : Covers R w := by
  rintro ⟨x,b⟩ hx
  cases x with
  | binary g => exact ⟨.inl g,rfl⟩
  | root i j hq a =>
    let q : Root r hr := ⟨(i,j),hq⟩
    obtain ⟨k,hk⟩ := h q a b hx
    exact ⟨.inr ⟨q,k⟩, congrArg (Name.root i j hq) hk⟩

def reindex (w : Word (RawName (A := A T) r hr)) (h : Covers R w) : Word (PublicName R) :=
  w.attach.map (fun x => ((h x.val x.property).choose,x.val.2))

theorem reindex_exact (w : Word (RawName (A := A T) r hr)) (h : Covers R w) :
    rename (publicInterpret R) (reindex R w h) = w := by
  simp only [rename, reindex, List.map_map, Function.comp_def]
  have hh : (fun l : {x // x ∈ w} =>
      (publicInterpret R (h l.val l.property).choose,l.val.2)) = Subtype.val := by
    funext l
    exact Prod.ext (h l.val l.property).choose_spec rfl
  rw [hh]
  exact List.attach_map_subtype_val _

def reindexedLaw (h : ∀ s : Trial B r hr, Covers R (word B r hr s)) :
    Trial B r hr → Word (PublicName R) :=
  fun s => reindex R (word B r hr s) (h s)

theorem reindexedLaw_exact (h : ∀ s : Trial B r hr, Covers R (word B r hr s))
    (s : Trial B r hr) :
    rename (publicInterpret R) (reindexedLaw R B h s) = word B r hr s :=
  reindex_exact _ _ _

end
end HaltingLCS.NativeQuadraticRowRegistry

#print axioms HaltingLCS.NativeQuadraticRowRegistry.reindexedLaw_exact
end

section -- NativeActualLiteralReindex

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 3150

/-! Native catalogue coverage gives an exact reindexing of every literal
seed into the parametric joint presentation's supplied registry. -/
namespace HaltingLCS.NativeQuadraticRowRegistry

open Papers.LowTotalDegree.BCSHalting HaltingGroupWitness
open HaltingLCSExtendTable HaltingLCSRootWords
open HaltingLCS.DetectingSupport
open HaltingLCS.LiteralTests (Root)
open HaltingLCS.NativeQuadraticAnalytic
open HaltingLCS.NativeLiteralFiveEmission (root manuscriptRank manuscriptRank_gt markerPair WeightedWord)
open HaltingLCS.NativeQuadraticFiveEmission
open HaltingLCS.NativeQuadraticBasisBridge
open HaltingLCS.NativeQuadraticFiveOccurrenceLaw
open HaltingLCS.NativeQuadraticSampleOccurrences (allSeeds mem_allSeeds)
open HaltingLCS.NativeRootRegistry (pairCode countAt countAt_eq_signed occurrencesOf_exact)
open HaltingLCS.NativeQuadraticRegistry
open HaltingLCS.NativeRootMassArithmetic (LabelRecord)
open HaltingLCS.NativeWordArrays HaltingLCS.NativeCoefficientRows

noncomputable section
variable (T : Wang.TileSet) (rs : List Row)
variable (hw : ∀ a ∈ rs, a.length = firstWidth T) (he : CorrectRows T rs)
variable (mark : Row) (hm : mark.length = (words 4 (count T)).length)
local notation "rr" => manuscriptRank
local notation "hh" => manuscriptRank_gt
local notation "BB" => nativeBases T rs hw he
local notation "Q₀" => (count T,rs)
local notation "RR" => actualRowRegistry T rs hw he mark hm
local notation "DD" => rowPairRegistry RR
attribute [local irreducible] manuscriptRank words NativeStableRootCode.standard

theorem every_trial_occurs (s : Trial BB rr hh) :
    ∃ t ∈ fromDense Q₀, t.1 = wireWord T rr hh BB s := by
  let w := wireWord T rr hh BB s
  let l := canonicalBranch T rr hh BB s.1
  have hl : w ∈ l := List.mem_map.mpr ⟨s.2, mem_allSeeds _ _,rfl⟩
  let t : WeightedWord := (w,1,5*l.length)
  have ht : t ∈ weighted l := (weighted_support l t).mpr ⟨w,hl,rfl⟩
  have hh' : t ∈ canonicalWeighted T rr hh BB := by
    simp only [canonicalWeighted, List.mem_append]
    rcases s with ⟨f,a⟩
    cases f
    · exact Or.inl (Or.inl (Or.inl (Or.inl ht)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ht)))
    · exact Or.inl (Or.inl (Or.inr ht))
    · exact Or.inl (Or.inr ht)
    · exact Or.inr ht
  exact ⟨t,(nativeWeighted_perm T rs hw he rr hh).mem_iff.mpr hh',rfl⟩

theorem actual_trial_covered (s : Trial BB rr hh) : Covers DD (word BB rr hh s) := by
  apply cover_from_roots
  intro q a b hab
  have hv := letter_valid BB rr hh s _ hab
  change a ∈ V2 (A T) at hv
  let aV : V2 (A T) := ⟨a,hv⟩
  let row := coeffWire T aV
  obtain ⟨t,ht,htEq⟩ := every_trial_occurs T rs hw he s
  have hmem : root (pairCode q) row b ∈ t.1 := by
    rw [htEq, wireWord_rawMap]
    refine List.mem_map.mpr ⟨(.root q.val.1 q.val.2 q.property a,b),hab,?_⟩
    simp [rawWire,hv,root,pairCode,row,aV]
  have hseen : 0 < countAt (pairCode q) row t.1 := by
    rw [countAt_eq_signed, occurrencesOf_exact]
    have hc := List.count_pos_iff.mpr hmem
    cases b <;> simp_all
  have hrow : row ∈ (actualRegistryRows T rs mark q).map Prod.fst := by
    rw [actualRegistryRows_names, labels_rows]
    exact mem_labelRows.mpr (Or.inl ⟨t,ht,hseen⟩)
  obtain ⟨y,hy,hval⟩ := List.mem_map.mp hrow
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hy
  let j' : Fin ((DD).width q) := j
  refine ⟨j',?_⟩
  change ((DD).label q j').val = aV.val
  apply congrArg (fun x : V2 (A T) => x.val)
  apply coeffWire_injective T
  have hwidth := actualRegistryRows_width T rs hw he mark hm q _ (List.get_mem _ j)
  change coeffWire T (HaltingLCS.NativeCoefficientProduct.interpret
    (NativeQuadraticDense.tileEquiv T.length) 4 ((actualRegistryRows T rs mark q).get j).1) = row
  rw [coeffWire_interpret T _ hwidth, hval]

def actualReindexedLaw : Trial BB rr hh → Word (PublicName DD) :=
  reindexedLaw DD BB (actual_trial_covered T rs hw he mark hm)

theorem actualReindexedLaw_exact (s : Trial BB rr hh) :
    rename (publicInterpret DD) (actualReindexedLaw T rs hw he mark hm s) = word BB rr hh s :=
  reindexedLaw_exact DD BB (actual_trial_covered T rs hw he mark hm) s

end
end HaltingLCS.NativeQuadraticRowRegistry

#print axioms HaltingLCS.NativeQuadraticRowRegistry.actual_trial_covered
#print axioms HaltingLCS.NativeQuadraticRowRegistry.actualReindexedLaw_exact
end

