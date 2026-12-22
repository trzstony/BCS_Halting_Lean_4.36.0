import GadgetPatterns

/-! Native entry point: an explicit occurrence-indexed weighted signed table
and the distinguished word W. The split involutions and the special
W/a/j word are the actual checked HaltingGroupWitness definitions. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace HaltingLCS.NativeLocalTemplates

open Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree.BCSHalting
open HaltingGroupWitness (Word Letter)

def encSignedLetter : (ℕ × Bool) ↪ List Bool := encPair encNat encBool
def encSignedWord : Word ℕ ↪ List Bool := encList encSignedLetter

def ordinaryCode (i : ℕ) (b : Bool) : ℕ := letterCode (.inl (i,b))
def aCode : ℕ := letterCode (HaltingGroupWitness.a ℕ)
def jCode : ℕ := letterCode (HaltingGroupWitness.j ℕ)

theorem ordinaryCode_fixedSign_polytime (b : Bool) :
    ComputableInPolyTime (fun i : ℕ => ordinaryCode i b) encNat encNat :=
  gadgetPair (const 0) (gadgetPair id' (const (bitCode b)))

def splitOne (x : ℕ × Bool) : List ℕ :=
  if x.2 then [ordinaryCode x.1 true,ordinaryCode x.1 false]
  else [ordinaryCode x.1 false,ordinaryCode x.1 true]

def splitWord (w : Word ℕ) : List ℕ := w.flatMap splitOne

theorem splitWord_exact (w : Word ℕ) :
    splitWord w = (HaltingGroupWitness.expand w).map letterCode := by
  simp only [splitWord, HaltingGroupWitness.expand, List.map_flatMap]
  apply congrArg List.flatten
  apply List.map_congr_left
  rintro ⟨i,b⟩ _
  cases b <;> rfl

theorem splitWord_polytime : ComputableInPolyTime splitWord encSignedWord encPlainWord := by
  have h : ComputableInPolyTime (id : ℕ × Bool → ℕ × Bool) encSignedLetter encSignedLetter := id'
  have ht := (ordinaryCode_fixedSign_polytime true).comp h.fst'
  have hf := (ordinaryCode_fixedSign_polytime false).comp h.fst'
  have hc : ComputableInPolyTime splitOne encSignedLetter encPlainWord :=
    h.snd'.ite (ht.cons' (hf.cons' (const []))) (hf.cons' (ht.cons' (const [])))
  exact flatMapWithInput id' (hc.comp (snd encSignedWord encSignedLetter))

theorem wordInverse_polytime :
    ComputableInPolyTime (HaltingGroupWitness.wordInverse (I := ℕ)) encSignedWord encSignedWord := by
  unfold HaltingGroupWitness.wordInverse
  have h (e : Word ℕ × (ℕ × Bool)) : (e.2.1, !e.2.2) = (fun x : ℕ × Bool => (x.1,!x.2)) e.2 := rfl
  let er := encPair encSignedWord encSignedLetter
  have hp : ComputableInPolyTime (fun x : Word ℕ × (ℕ × Bool) => (x.2.1, !x.2.2)) er encSignedLetter :=
    (snd encSignedWord encSignedLetter).fst'.prod (bool_not.comp (snd encSignedWord encSignedLetter).snd')
  exact mapWithInput (listReverse encSignedLetter) hp

def specialWord (w : Word ℕ) : List ℕ :=
  splitWord w ++ [aCode] ++ splitWord (HaltingGroupWitness.wordInverse w) ++ [aCode,jCode]

theorem specialWord_polytime :
    ComputableInPolyTime specialWord encSignedWord encPlainWord := by
  have ha := listAppend encNat
  have hLeft := ha.comp (splitWord_polytime.prod (const [aCode]))
  have hMiddle := ha.comp (hLeft.prod (splitWord_polytime.comp wordInverse_polytime))
  exact ha.comp (hMiddle.prod (const [aCode,jCode]))

theorem specialWord_exact {R : Type} (rels : R → Word ℕ) (w : Word ℕ) :
    specialWord w = (HaltingGroupWitness.markedRelators rels w (.inr ())).map letterCode := by
  simp [specialWord, HaltingGroupWitness.markedRelators, splitWord_exact, aCode, jCode]

abbrev SignedWeighted := Word ℕ × Weight
abbrev SignedInput := List SignedWeighted × Word ℕ
def encSignedWeighted : SignedWeighted ↪ List Bool := encPair encSignedWord encMass
def encSignedInput : SignedInput ↪ List Bool := encPair (encList encSignedWeighted) encSignedWord

def splitInput (x : SignedInput) : PlainInput :=
  (x.1.map fun y => (splitWord y.1,y.2),specialWord x.2)

theorem splitInput_polytime :
    ComputableInPolyTime splitInput encSignedInput encPlainInput := by
  have hx : ComputableInPolyTime (id : SignedInput → SignedInput) encSignedInput encSignedInput := id'
  have hy := snd encSignedInput encSignedWeighted
  exact (mapWithInput hx.fst' ((splitWord_polytime.comp hy.fst').prod hy.snd')).prod
    (specialWord_polytime.comp hx.snd')

def compileSigned (L : ℕ) (x : SignedInput) : WeightedRows :=
  compilePlain L (splitInput x)

theorem compileSigned_polytime (L : ℕ) :
    ComputableInPolyTime (compileSigned L) encSignedInput encWeightedRows :=
  (compilePlain_polytime L).comp splitInput_polytime

theorem splitWord_length (w : Word ℕ) : (splitWord w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases x with
    | mk i b =>
      change (splitOne (i,b) ++ splitWord w).length = 2 * (w.length + 1)
      rw [List.length_append, ih]
      cases b <;> simp [splitOne, Nat.mul_succ, Nat.add_comm]

theorem specialWord_length (w : Word ℕ) : (specialWord w).length = 4 * w.length + 3 := by
  simp only [specialWord, List.length_append, splitWord_length, List.length_cons, List.length_nil,
    HaltingGroupWitness.wordInverse, List.length_map, List.length_reverse]
  omega

end HaltingLCS.NativeLocalTemplates
