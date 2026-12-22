import NativePointTables

/-! The three ordered node families of the actual partial-sum check.
Production is by framed lists; equal point payloads remain different slots. -/
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace HaltingLCS.NativePartialNodes

open Turing.MultiTapeTM ComputableInPolyTime

abbrev FieldWord := List Bool
abbrev Point := List FieldWord
abbrev NodeInput := FieldWord × (FieldWord × (List FieldWord × (List FieldWord × (Point × Point))))
def encPoint : Point ↪ List Bool := encList encBits
def encNodeInput : NodeInput ↪ List Bool :=
  encPair encBits (encPair encBits (encPair encPoint (encPair encPoint (encPair encPoint encPoint))))

def overwrite (z : Point) (j : ℕ) (a : FieldWord) : Point :=
  z.take j ++ [a] ++ z.drop (j + 1)

theorem overwrite_polytime : ComputableInPolyTime
    (fun x : Point × (ℕ × FieldWord) => overwrite x.1 x.2.1 x.2.2)
    (encPair encPoint (encPair encUnary encBits)) encPoint := by
  have hz := fst encPoint (encPair encUnary encBits)
  have ht := snd encPoint (encPair encUnary encBits)
  exact listAppend' (listAppend' (listTakeWithInput hz ht.fst') (ht.snd'.cons' (const [])))
    (listDropWithInput hz (unary_add' ht.fst' (const 1)))

def wireTag (tag : FieldWord) (i j : Point) : Point := tag :: (i ++ j)

theorem wireTag_polytime : ComputableInPolyTime
    (fun x : FieldWord × (Point × Point) => wireTag x.1 x.2.1 x.2.2)
    (encPair encBits (encPair encPoint encPoint)) encPoint := by
  have h := fst encBits (encPair encPoint encPoint)
  have q := snd encBits (encPair encPoint encPoint)
  exact h.cons' (listAppend' q.fst' q.snd')

def zeroRow (x : NodeInput) : Point := x.2.2.2.2.1.map (fun _ => x.1)

theorem zeroRow_polytime : ComputableInPolyTime zeroRow encNodeInput encPoint := by
  have h : ComputableInPolyTime (id : NodeInput → NodeInput) encNodeInput encNodeInput := id'
  exact mapWithInput h.snd'.snd'.snd'.snd'.fst' (h.fst'.comp (fst encNodeInput encBits))

def xNode (x : NodeInput) : Point :=
  wireTag x.2.1 (zeroRow x) x.2.2.2.2.2

theorem xNode_polytime : ComputableInPolyTime xNode encNodeInput encPoint := by
  have h : ComputableInPolyTime (id : NodeInput → NodeInput) encNodeInput encNodeInput := id'
  exact wireTag_polytime.comp (h.snd'.fst'.prod (zeroRow_polytime.prod h.snd'.snd'.snd'.snd'.snd'))

def tableNodes (x : NodeInput) : List Point :=
  x.2.2.1.map fun t => wireTag t x.2.2.2.2.1 x.2.2.2.2.2

theorem tableNodes_polytime : ComputableInPolyTime tableNodes encNodeInput (encList encPoint) := by
  have h : ComputableInPolyTime (id : NodeInput → NodeInput) encNodeInput encNodeInput := id'
  have r := h.snd'.snd'.snd'.snd'
  exact mapWithInput h.snd'.snd'.fst'
    (wireTag_polytime.comp ((snd encNodeInput encBits).prod (r.comp (fst encNodeInput encBits))))

def substituteNodes (x : NodeInput) (j : ℕ) : List Point :=
  x.2.2.2.1.map fun a =>
    wireTag (x.2.2.1.getD j []) x.2.2.2.2.1 (overwrite x.2.2.2.2.2 j a)

theorem substituteNodes_polytime : ComputableInPolyTime
    (fun x : NodeInput × ℕ => substituteNodes x.1 x.2)
    (encPair encNodeInput encUnary) (encList encPoint) := by
  let ei := encPair encNodeInput encUnary
  let es := encPair ei encBits
  have h := fst encNodeInput encUnary
  have j := snd encNodeInput encUnary
  have t := (snd ei encBits)
  have p := fst ei encBits
  have r := h.snd'.snd'.snd'.snd'.comp p
  have hn := listGetDWithInput (h.snd'.snd'.fst') j []
  have hNew := overwrite_polytime.comp (r.snd'.prod ((j.comp p).prod t))
  exact mapWithInput h.snd'.snd'.snd'.fst'
    (wireTag_polytime.comp ((hn.comp p).prod (r.fst'.prod hNew)))

def nodes (x : NodeInput) : List Point :=
  [xNode x] ++ tableNodes x ++ (List.range x.2.2.2.2.2.length).flatMap (substituteNodes x)

theorem nodes_polytime : ComputableInPolyTime nodes encNodeInput (encList encPoint) := by
  have h : ComputableInPolyTime (id : NodeInput → NodeInput) encNodeInput encNodeInput := id'
  have hs := range.comp ((length_list encBits).comp h.snd'.snd'.snd'.snd'.snd')
  exact listAppend' (listAppend' (xNode_polytime.cons' (const [])) tableNodes_polytime)
    (flatMapWithInput hs substituteNodes_polytime)

end HaltingLCS.NativePartialNodes
