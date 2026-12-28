import NativeRevisionGroupWeighted
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

namespace HaltingLCS.NativeRevisionGroupSplit
open Turing.MultiTapeTM ComputableInPolyTime
abbrev encWord {A : Type} (e : A ↪ List Bool) : Word A ↪ List Bool := encList (encPair e encBool)

abbrev Wire := ℕ × List (Word ℕ) × Word ℕ

abbrev encWire : Wire ↪ List Bool :=
  encPair encUnary (encPair (encList (encWord encUnary)) (encWord encUnary))

def fresh (n i : ℕ) (b inv : Bool) : ℕ × Bool :=
  (n+2*i+b.toNat, inv)

def splitWire (p : ℕ × Word ℕ × ℕ) : List (Word ℕ) :=
  let (n,w,i) := p
  let a := w.getD 0 (0,false)
  let b := w.getD 1 (0,false)
  let c := w.getD 2 (0,false)
  let d := w.getD 3 (0,false)
  let e := w.getD 4 (0,false)
  if w.length = 4 then
    [[a,b,fresh n i false true],[fresh n i false false,c,d]]
  else if w.length = 5 then
    [[a,b,fresh n i false true],[fresh n i false false,c,fresh n i true true],
       [fresh n i true false,d,e]]
  else [w]

def shortenWire (p : Wire) : Wire :=
  (p.1+2*p.2.1.length,
    p.2.1.zipIdx.flatMap (fun q => splitWire (p.1,q.1,q.2)),
    p.2.2)

def encodeName (n : ℕ) : New ℕ → ℕ
  | .inl a => a
  | .inr (i,b) => n+2*i+b.toNat

def encodeSplitWord (n : ℕ) (w : Word (New ℕ)) : Word ℕ :=
  w.map (fun l => (encodeName n l.1, l.2))

theorem split_wire_exact (n i : ℕ) (w : Word ℕ) :
    splitWire (n,w,i) = (split i w).map (encodeSplitWord n) := by
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f,w⟩⟩⟩⟩⟩⟩
  all_goals simp [splitWire, split, lift, encodeSplitWord, encodeName, fresh, z, Function.comp_def]

theorem shortenWire_exact (p : Wire) :
    (shortenWire p).2.1 = (allRows p.2.1).map (encodeSplitWord p.1) := by
  have he : p.2.1.zipIdx = List.ofFn (fun i : Fin p.2.1.length => (p.2.1.get i, i.val)) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      rw [List.getElem_zipIdx,List.getElem_ofFn]
      simp
  simp only [shortenWire, allRows, List.flatMap_def, he, List.map_ofFn,
    List.map_flatten, Function.comp_def, split_wire_exact]

theorem fresh_polytime (b inv : Bool) :
    ComputableInPolyTime (fun p : ℕ × ℕ => fresh p.1 p.2 b inv)
      (encPair encUnary encUnary) (encPair encUnary encBool) := by
  have h := unary_add' (fst encUnary encUnary)
    (unary_add' (unary_mul' (const 2) (snd encUnary encUnary)) (const b.toNat))
  simpa [fresh, Nat.add_assoc] using h.prod (const inv)

theorem splitWire_polytime :
    ComputableInPolyTime splitWire (encPair encUnary (encPair (encWord encUnary) encUnary))
        (encList (encWord encUnary)) := by
  let ew := encList (encPair encUnary encBool)
  let el := encPair encUnary encBool
  let h := snd encUnary (encPair ew encUnary)
  let hn := fst encUnary (encPair ew encUnary)
  let hw := h.fst'
  let hi := h.snd'
  let a := listGetDWithInput hw (const 0) (0,false)
  let b := listGetDWithInput hw (const 1) (0,false)
  let c := listGetDWithInput hw (const 2) (0,false)
  let d := listGetDWithInput hw (const 3) (0,false)
  let e := listGetDWithInput hw (const 4) (0,false)
  let f (b inv : Bool) := (fresh_polytime b inv).comp (hn.prod hi)
  let r1 := a.cons' (b.cons' ((f false true).cons' (const [])))
  let r2 := (f false false).cons' (c.cons' (d.cons' (const [])))
  let r3 := (f false false).cons' (c.cons' ((f true true).cons' (const [])))
  let r4 := (f true false).cons' (d.cons' (e.cons' (const [])))
  let hlen := (length (encPair encUnary encBool)).comp hw
  exact ite_decide (decide_eq' hlen (const 4)) (r1.cons' (r2.cons' (const [])))
    (ite_decide (decide_eq' hlen (const 5))
      (r1.cons' (r3.cons' (r4.cons' (const [])))) (hw.cons' (const [])))

theorem shortenWire_polytime : ComputableInPolyTime shortenWire encWire encWire := by
  let ew := encList (encPair encUnary encBool)
  let hn := fst encUnary (encPair (encList ew) ew)
  let hr := (snd encUnary (encPair (encList ew) ew)).fst'
  let hm := (snd encUnary (encPair (encList ew) ew)).snd'
  let a := fst encWire (encPair ew encUnary)
  let b := snd encWire (encPair ew encUnary)
  have hstep : ComputableInPolyTime
      (fun p : Wire × (Word ℕ × ℕ) => splitWire (p.1.1,p.2.1,p.2.2))
      (encPair encWire (encPair ew encUnary)) (encList ew) := by
    exact splitWire_polytime.comp ((hn.comp a).prod b)
  have hz := flatMapWithInput (f := fun (x : Wire) (q : Word ℕ × ℕ) => splitWire (x.1,q.1,q.2)) ((zipIdx ew).comp hr) hstep
  exact (unary_add' hn (unary_mul' (const 2) ((length ew).comp hr))).prod (hz.prod hm)

#print axioms split_wire_exact
#print axioms shortenWire_exact
#print axioms shortenWire_polytime

end HaltingLCS.NativeRevisionGroupSplit
