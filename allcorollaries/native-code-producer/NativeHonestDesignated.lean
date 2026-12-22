import NativeCodeScopedTagFidelity
import NativeHonestDualCatalogue

set_option autoImplicit false
set_option maxHeartbeats 360000

/-! Assign the single nonzero Bob input mask to the existing named root
letter. Other Fourier masks stay scoped by the actual root pair. -/
namespace HaltingLCS.NativeHonestDesignated

open Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeCodeScopedTags (Catalogue encCatalogue Raw Public Designated encDesignated
  ScopeData encScope encPairKey identify identify_polytime scopeName identify_inj_on)
open HaltingLCS.NativeLiteralFiveEmission (Pair)

abbrev Origin := ℕ × Public
abbrev Source := Pair × (Catalogue × List Origin)
def encOrigin : Origin ↪ List Bool := encPair encNat NativeLiteralFiveEmission.encName
def encSource : Source ↪ List Bool :=
  encPair encPairKey (encPair encCatalogue (encList encOrigin))

def inputTag (j : ℕ) : NativeCodeFourierWords.Name := (true,j,[true])

theorem inputTag_polytime :
    ComputableInPolyTime inputTag encNat NativeCodeFourierWords.encName := by
  exact (const true).prod (id'.prod (const [true]))

def entry (x : Catalogue × Origin) : Raw × Public :=
  (identify (x.1,inputTag x.2.1),x.2.2)

theorem entry_polytime :
    ComputableInPolyTime entry (encPair encCatalogue encOrigin) NativeCodeScopedTags.encDesignatedEntry := by
  let h := snd encCatalogue encOrigin
  exact (identify_polytime.comp ((fst encCatalogue encOrigin).prod
    (inputTag_polytime.comp h.fst'))).prod h.snd'

def scope (p : Source) : ScopeData :=
  (p.1,p.2.2.map fun x => entry (p.2.1,x))

theorem scope_polytime : ComputableInPolyTime scope encSource encScope := by
  let e := encPair encCatalogue (encList encOrigin)
  let h := snd encPairKey e
  have hmap : ComputableInPolyTime
      (fun p : Source => p.2.2.map (fun x => entry (p.2.1,x))) encSource encDesignated :=
    mapWithInput h.snd'
      (entry_polytime.comp ((h.fst'.comp (fst encSource encOrigin)).prod
        (snd encSource encOrigin)))
  exact (fst encPairKey e).prod hmap

theorem scoped_input (p : Source) (j : ℕ) (v : Public)
    (hj : (j,v) ∈ p.2.2) (hCat : inputTag j ∈ p.2.1)
    (hFunc : ∀ w, (j,w) ∈ p.2.2 → w = v) :
    scopeName (scope p,identify (p.2.1,inputTag j)) = .inl v := by
  let g := identify (p.2.1,inputTag j)
  let l : Designated := (scope p).2.filter (fun z => z.1 == g)
  have hv : (g,v) ∈ l := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_map.mpr ⟨(j,v),hj,rfl⟩, by simp⟩
  have hv' (a : Raw × Public) (ha : a ∈ l) : a.2 = v := by
    obtain ⟨ha₁,ha₂⟩ := List.mem_filter.mp ha
    obtain ⟨⟨j',v'⟩,hj',rfl⟩ := List.mem_map.mp ha₁
    have he : identify (p.2.1,inputTag j) = identify (p.2.1,inputTag j') :=
      (beq_iff_eq.mp ha₂).symm
    have hn := congrArg (fun q : NativeCodeFourierWords.Name => q.2.1)
      (identify_inj_on _ _ _ hCat he)
    change j = j' at hn
    exact hFunc v' (hn.symm ▸ hj')
  change (l.map (fun a => (Sum.inl a.2 : NativeCodeScopedTags.Name))).headD (.inr (p.1,g) : NativeCodeScopedTags.Name) = Sum.inl v
  cases hl : l with
  | nil => simp [hl] at hv
  | cons a as =>
    have ha := hv' a (by simp [hl])
    simp only [List.map_cons,List.headD_cons,ha]

/-- No aliases outside the distinguished Bob-input catalog are added. -/
theorem scoped_noninput (p : Source) (q : NativeCodeFourierWords.Name)
    (hCat : q ∈ p.2.1) (h : ∀ j v, (j,v) ∈ p.2.2 → q ≠ inputTag j) :
    scopeName (scope p,identify (p.2.1,q)) = .inr (p.1,identify (p.2.1,q)) := by
  let g := identify (p.2.1,q)
  have hn : (scope p).2.filter (fun z => z.1 == g) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a ha
    obtain ⟨ha₁,ha₂⟩ := List.mem_filter.mp ha
    obtain ⟨⟨j,v⟩,hj,rfl⟩ := List.mem_map.mp ha₁
    have he : identify (p.2.1,q) = identify (p.2.1,inputTag j) :=
      (beq_iff_eq.mp ha₂).symm
    exact h j v hj (identify_inj_on _ _ _ hCat he)
  change (((scope p).2.filter (fun z => z.1 == g)).map _).headD (Sum.inr (p.1,g) : NativeCodeScopedTags.Name) = Sum.inr (p.1,g)
  rw [hn]
  rfl

end HaltingLCS.NativeHonestDesignated

#print axioms HaltingLCS.NativeHonestDesignated.scope_polytime
#print axioms HaltingLCS.NativeHonestDesignated.scoped_input
#print axioms HaltingLCS.NativeHonestDesignated.scoped_noninput
