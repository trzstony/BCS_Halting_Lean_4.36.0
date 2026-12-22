import NativeCodeFourierWords
import NativeCodeExtras
import NativeLiteralFiveTemplates

set_option maxHeartbeats 155000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency true

/-! Shared tagging of the native Fourier and additive-completion words.
Fourier names first get their position in the supplied ordered catalogue.
A supplied designation map identifies exactly the public root names; all
other additive generators stay private to their actual root scope. -/
namespace HaltingLCS.NativeCodeScopedTags

open Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeBasisParametricFive (WireName)
open HaltingLCS.NativeLiteralFiveEmission (Pair)

abbrev Raw := NativeCodeExtras.Gen
abbrev Public := WireName
abbrev Name := Public ⊕ (Pair × Raw)
abbrev Word := List (Name × Bool)
abbrev Weighted := Word × (ℕ × ℕ)
abbrev Designated := List (Raw × Public)

def encPairKey : Pair ↪ List Bool := encPair encNat encNat

def encName : Name ↪ List Bool :=
  encSum NativeLiteralFiveEmission.encName (encPair encPairKey NativeCodeExtras.encGen)
def encWord : Word ↪ List Bool := encList (encPair encName encBool)
def encWeighted : Weighted ↪ List Bool := encPair encWord (encPair encNat encNat)
def encDesignatedEntry : (Raw × Public) ↪ List Bool :=
  encPair NativeCodeExtras.encGen NativeLiteralFiveEmission.encName
def encDesignated : Designated ↪ List Bool := encList encDesignatedEntry

abbrev Catalogue := List NativeCodeFourierWords.Name
def encCatalogue : Catalogue ↪ List Bool := encList NativeCodeFourierWords.encName

def identify (p : Catalogue × NativeCodeFourierWords.Name) : Raw :=
  NativeCodeExtras.original (@List.idxOf NativeCodeFourierWords.Name instBEqOfDecidableEq p.2 p.1)

theorem identify_polytime :
    ComputableInPolyTime identify (encPair encCatalogue NativeCodeFourierWords.encName) NativeCodeExtras.encGen := by
  let e := NativeCodeFourierWords.encName
  have hi := idxOfWithInput (fst encCatalogue e) (snd encCatalogue e)
  exact (const (encOut := encUnary) 0).prod (hi.prod (const (encOut := encUnary) 0))

def identifyWord (p : Catalogue × NativeCodeFourierWords.Word) : NativeCodeExtras.Word :=
  p.2.map (fun a => (identify (p.1,a.1),a.2))

theorem identifyWord_polytime : ComputableInPolyTime identifyWord
      (encPair encCatalogue NativeCodeFourierWords.encWord) NativeCodeExtras.encWord := by
  let ew := NativeCodeFourierWords.encWord
  let el := NativeCodeFourierWords.encSigned
  let ei := encPair encCatalogue ew
  let hs := fst ei el
  let ha := snd ei el
  have hname : ComputableInPolyTime
      (fun p : (Catalogue × NativeCodeFourierWords.Word) × NativeCodeFourierWords.Signed =>
        identify (p.1.1,p.2.1)) (encPair ei el) NativeCodeExtras.encGen :=
    identify_polytime.comp (hs.fst'.prod ha.fst')
  exact mapWithInput (snd encCatalogue ew) (hname.prod ha.snd')

abbrev ScopeData := Pair × Designated
def encScope : ScopeData ↪ List Bool := encPair encPairKey encDesignated
def encScopeRaw : (ScopeData × Raw) ↪ List Bool := encPair encScope NativeCodeExtras.encGen

def scopeName (p : ScopeData × Raw) : Name :=
  ((p.1.2.filter (fun x => x.1 == p.2)).map (fun x => (Sum.inl x.2 : Name))).headD
    (.inr (p.1.1,p.2))

theorem scoped_polytime : ComputableInPolyTime scopeName encScopeRaw encName := by
  let eg := NativeCodeExtras.encGen
  let e := encScopeRaw
  have hp : ComputableInPolyTime (fun p : ScopeData × Raw => p.1) e encScope := fst encScope eg
  have hg : ComputableInPolyTime (fun p : ScopeData × Raw => p.2) e eg := snd encScope eg
  have hk : ComputableInPolyTime
      (fun p : (ScopeData × Raw) × (Raw × Public) => p.2.1 == p.1.2)
      (encPair e encDesignatedEntry) encBool :=
    ((snd e encDesignatedEntry).fst').beq (hg.comp (fst e encDesignatedEntry))
  have hf : ComputableInPolyTime
      (fun p : ScopeData × Raw => p.1.2.filter (fun x => x.1 == p.2))
      e encDesignated :=
    filterWithInput (test := fun (p : ScopeData × Raw) x => x.1 == p.2) hp.snd' hk
  have hnone : ComputableInPolyTime
      (fun p : ScopeData × Raw => (Sum.inr (p.1.1,p.2) : Name)) e encName :=
    (sumInr NativeLiteralFiveEmission.encName (encPair encPairKey eg)).comp (hp.fst'.prod hg)
  have hsome : ComputableInPolyTime (fun p : Raw × Public => (Sum.inl p.2 : Name))
      encDesignatedEntry encName :=
    (sumInl NativeLiteralFiveEmission.encName (encPair encPairKey eg)).comp
      (snd eg NativeLiteralFiveEmission.encName)
  have hmap : ComputableInPolyTime
      (fun p : ScopeData × Raw => (p.1.2.filter (fun x => x.1 == p.2)).map (fun x => (Sum.inl x.2 : Name)))
      e (encList encName) := (map hsome).comp hf
  exact listHeadDWithInput hmap hnone

def scopeWord (p : ScopeData × NativeCodeExtras.Word) : Word :=
  p.2.map (fun l => (scopeName (p.1,l.1),l.2))

attribute [local irreducible] scopeName

theorem scopeWord_polytime :
    ComputableInPolyTime scopeWord (encPair encScope NativeCodeExtras.encWord) encWord := by
  let e := encPair encScope NativeCodeExtras.encWord
  let el := NativeCodeExtras.encLetter
  let hp := fst e el
  let hl := snd e el
  have hname : ComputableInPolyTime (fun p : (ScopeData × NativeCodeExtras.Word) × NativeCodeExtras.Letter =>
      scopeName (p.1.1,p.2.1)) (encPair e el) encName :=
    scoped_polytime.comp (hp.fst'.prod hl.fst')
  unfold scopeWord
  exact mapWithInput (snd encScope NativeCodeExtras.encWord) (hname.prod hl.snd')

theorem scoped_private (p : ScopeData × Raw) (h : p.1.2.find? (fun x => x.1 == p.2) = none) :
    scopeName p = .inr (p.1.1,p.2) := by
  simp only [scopeName, List.headD_eq_head?_getD, List.head?_map, List.head?_filter, h,
    Option.map_none, Option.getD_none]

theorem scoped_public (p : ScopeData × Raw) (x : Raw × Public)
    (h : p.1.2.find? (fun x => x.1 == p.2) = some x) : scopeName p = .inl x.2 := by
  simp only [scopeName, List.headD_eq_head?_getD, List.head?_map, List.head?_filter, h,
    Option.map_some, Option.getD_some]


end HaltingLCS.NativeCodeScopedTags

#print axioms HaltingLCS.NativeCodeScopedTags.identifyWord_polytime
#print axioms HaltingLCS.NativeCodeScopedTags.scopeWord_polytime
#print axioms HaltingLCS.NativeCodeScopedTags.scoped_private
#print axioms HaltingLCS.NativeCodeScopedTags.scoped_public
