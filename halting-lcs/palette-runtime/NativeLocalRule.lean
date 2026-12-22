import NativeTransitionLookup

/-! Native finite-record local verifier. The program uses exactly the framed
table lookup, binary equality, and the separator and update rules. -/

namespace HaltingLCS.NativeLocalRule

open Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeTransitionLookup
open HaltingLCS.NormalizationWirePolyTime (Address SymbolCode)

abbrev Head := Bool × Address
abbrev Cell := SymbolCode × Head
abbrev Site := Bool × Bool × Cell
abbrev Quad := Site × Site × Site × Site
abbrev Env := Table × SymbolCode × SymbolCode
abbrev Input := Env × Quad

def encHead : Head ↪ List Bool := encPair encBool encAddress
def encCell : Cell ↪ List Bool := encPair encSymbol encHead
def encSite : Site ↪ List Bool := encPair encBool (encPair encBool encCell)
def encQuad : Quad ↪ List Bool := encPair encSite (encPair encSite (encPair encSite encSite))
def encEnv : Env ↪ List Bool := encPair encTable (encPair encSymbol encSymbol)
def encInput : Input ↪ List Bool := encPair encEnv encQuad

structure Program {X A : Type} (ei : X ↪ List Bool) (ea : A ↪ List Bool) where
  run : X → A
  poly : ComputableInPolyTime run ei ea

namespace Program

variable {X A B : Type} {ei : X ↪ List Bool} {ea : A ↪ List Bool} {eb : B ↪ List Bool}

def constant (a : A) : Program ei ea := ⟨fun _ => a, const a⟩
def identity : Program ei ei := ⟨id, id'⟩
def pair (a : Program ei ea) (b : Program ei eb) : Program ei (encPair ea eb) :=
  ⟨fun x => (a.run x, b.run x), a.poly.prod b.poly⟩
def fst (p : Program ei (encPair ea eb)) : Program ei ea :=
  ⟨fun x => (p.run x).1, p.poly.fst'⟩
def snd (p : Program ei (encPair ea eb)) : Program ei eb :=
  ⟨fun x => (p.run x).2, p.poly.snd'⟩
def equal [DecidableEq A] (a b : Program ei ea) : Program ei encBool :=
  ⟨fun x => decide (a.run x = b.run x), decide_eq' a.poly b.poly⟩
def both (a b : Program ei encBool) : Program ei encBool :=
  ⟨fun x => a.run x && b.run x, bool_and' a.poly b.poly⟩
def either (a b : Program ei encBool) : Program ei encBool :=
  ⟨fun x => a.run x || b.run x, bool_or' a.poly b.poly⟩
def neg (a : Program ei encBool) : Program ei encBool :=
  ⟨fun x => !a.run x, bool_not.comp a.poly⟩
def select (test : Program ei encBool) (a b : Program ei ea) : Program ei ea :=
  ⟨fun x => if test.run x then a.run x else b.run x, test.poly.ite' a.poly b.poly⟩
def implies (a b : Program ei encBool) : Program ei encBool := a.neg.either b
def action (tab : Program ei encTable) (q : Program ei encAddress) (a : Program ei encSymbol) :
    Program ei encAction :=
  ⟨fun x => lookup (tab.run x, q.run x, a.run x),
    lookup_polytime.comp (tab.poly.prod (q.poly.prod a.poly))⟩

end Program

open Program

section Kernel

variable {X : Type} {ei : X ↪ List Bool}

def getAction (table : Program ei encTable) (c : Program ei encCell) : Program ei encAction :=
  table.action c.snd.snd c.fst

def absent : Head := (false, (0, 0))

def arriving (table : Program ei encTable) (c : Program ei encCell) (wall : Program ei encBool)
    (dir : ℕ) : Program ei encHead :=
  let a := getAction table c
  let matchHead := c.snd.fst.both (wall.neg.both (a.fst.equal (constant dir)))
  matchHead.select ((constant true).pair a.snd.fst) (constant absent)

def updated (table : Program ei encTable) (a b c : Program ei encCell)
    (leftWall rightWall : Program ei encBool) : Program ei encCell :=
  let r := getAction table b
  let arrivalLeft := arriving table a leftWall 2
  let arrivalRight := arriving table c rightWall 1
  let enter := b.fst.pair (arrivalLeft.fst.select arrivalLeft arrivalRight)
  let leave := b.fst.pair (constant absent)
  let write := r.snd.snd.pair ((constant true).pair r.snd.fst)
  b.snd.fst.select ((r.fst.equal (constant 0)).select b ((r.fst.equal (constant 3)).select write leave)) enter

def guarded (table : Program ei encTable) (b : Program ei encCell)
    (leftWall rightWall : Program ei encBool) : Program ei encBool :=
  let r := getAction table b
  let hitsWall := ((r.fst.equal (constant 1)).both leftWall).either
    ((r.fst.equal (constant 2)).both rightWall)
  (b.snd.fst.both hitsWall).neg

end Kernel

def verifierProgram : Program encInput encBool :=
  let I := identity (ei := encInput)
  let table := I.fst.fst
  let blank := I.fst.snd.fst
  let marker := I.fst.snd.snd
  let a := I.snd.fst
  let b := I.snd.snd.fst
  let c := I.snd.snd.snd.fst
  let e := I.snd.snd.snd.snd
  let va := a.fst
  let vb := b.fst
  let vc := c.fst
  let ve := e.fst
  let hb := b.snd.fst
  let hc := c.snd.fst
  let he := e.snd.fst
  let ba := a.snd.snd
  let bb := b.snd.snd
  let bc := c.snd.snd
  let be := e.snd.snd
  let initialCell := va.select
    (marker.pair (constant (true, (0, 0)))) (blank.pair (constant absent))
  let step := (guarded table bb va vc).both (be.equal (updated table ba bb bc va vc))
  let accepts := bb.snd.fst.both ((getAction table bb).fst.equal (constant 0))
  (vb.equal ve).both ((hb.equal hc).both
    ((vb.implies vc.neg).both ((hb.implies he.neg).both
      (((hb.both vb.neg).implies (be.equal initialCell)).both
        ((((vb.neg.both hb.neg).both he.neg).implies step).both
          ((((vb.neg.both hb.neg).both he).both va).implies accepts))))))

def verify (a : Input) : Bool := verifierProgram.run a

theorem verify_polytime : ComputableInPolyTime verify encInput encBool := verifierProgram.poly

end HaltingLCS.NativeLocalRule

#print axioms HaltingLCS.NativeLocalRule.verify_polytime
