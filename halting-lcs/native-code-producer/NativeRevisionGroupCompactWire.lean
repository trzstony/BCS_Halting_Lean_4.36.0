import NativeRevisionGroupWire

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 250000
namespace HaltingLCS.NativeRevisionGroupCompactWire
open Turing.MultiTapeTM ComputableInPolyTime
open NativeRevisionGroupSplit (Wire encWire)
abbrev Word := NativeRevisionGroupSplit.Word
abbrev WeightedRow (A : Type) := Word A × (ℕ × ℕ)
abbrev Rows (A : Type) := List (WeightedRow A)
abbrev EncodedInput (A : Type) := Rows A × Word A
abbrev encWord {A : Type} (e : A ↪ List Bool) : Word A ↪ List Bool :=
  encList (encPair e encBool)
abbrev encRow {A : Type} (e : A ↪ List Bool) : WeightedRow A ↪ List Bool :=
  encPair (encWord e) (encPair encNat encNat)
abbrev encRows {A : Type} (e : A ↪ List Bool) : Rows A ↪ List Bool := encList (encRow e)
abbrev encOutput {A : Type} (e : A ↪ List Bool) : EncodedInput A ↪ List Bool :=
  encPair (encRows e) (encWord e)
variable {A : Type} [DecidableEq A]

def inventory (z : EncodedInput A) : List A :=
  z.2.map Prod.fst ++ z.1.flatMap (fun r => r.1.map Prod.fst)

def letter (p : List A × (A × Bool)) : ℕ × Bool :=
  (@List.idxOf A instBEqOfDecidableEq p.2.1 p.1,p.2.2)

def word (p : List A × Word A) : Word ℕ :=
  p.2.map (fun l => letter (p.1,l))

def compact (z : EncodedInput A) : Wire :=
  ( (inventory z).length, z.1.map (fun r => word (inventory z,r.1)),
    word (inventory z,z.2))

theorem inventory_polytime (e : A ↪ List Bool) :
    ComputableInPolyTime (inventory (A := A)) (encOutput e) (encList e) := by
  have wordNames : ComputableInPolyTime (List.map (Prod.fst : A × Bool → A))
      (encWord e) (encList e) := map (fst e encBool)
  have rowNames : ComputableInPolyTime (fun r : WeightedRow A => r.1.map Prod.fst)
      (encRow e) (encList e) := wordNames.comp (fst (encWord e) (encPair encNat encNat))
  have relNames : ComputableInPolyTime (fun l : Rows A => l.flatMap (fun r => r.1.map Prod.fst))
      (encRows e) (encList e) :=
    flatMapWithInput id' (rowNames.comp (snd (encRows e) (encRow e)))
  exact listAppend' (wordNames.comp (snd (encRows e) (encWord e)))
    (relNames.comp (fst (encRows e) (encWord e)))

theorem word_polytime (e : A ↪ List Bool) :
    ComputableInPolyTime word (encPair (encList e) (encWord e)) (encWord encUnary) := by
  let ee := encPair (encList e) (encWord e)
  let l := encPair e encBool
  have inv := (fst (encList e) (encWord e)).comp (fst ee l)
  have z := snd ee l
  exact mapWithInput (snd (encList e) (encWord e))
    ((idxOfWithInput inv z.fst').prod z.snd')

theorem compact_polytime (e : A ↪ List Bool) :
    ComputableInPolyTime compact (encOutput e) encWire := by
  let ei := encOutput e
  have hi := inventory_polytime e
  have hr := fst (encRows e) (encWord e)
  have hm := snd (encRows e) (encWord e)
  have hp := (word_polytime e).comp
    ((hi.comp (fst ei (encRow e))).prod ((snd ei (encRow e)).fst'))
  change ComputableInPolyTime _ _ (encPair encUnary (encPair (encList (encWord encUnary)) (encWord encUnary)))
  exact ((length e).comp hi).prod ((mapWithInput hr hp).prod ((word_polytime e).comp (hi.prod hm)))

end HaltingLCS.NativeRevisionGroupCompactWire

#print axioms HaltingLCS.NativeRevisionGroupCompactWire.compact_polytime
