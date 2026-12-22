import NativeCVYInventory

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency true

namespace HaltingLCS.NativeCVYPrepared

open Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeCVYInventory HaltingLCS.NativeCVYExposureGeometry
open HaltingLCS.NativeCVYDrawOccurrences (PointMass encPointMass Occurrence encOccurrence)

abbrev Input := LocationInput × List PointMass
def inputEncoding : Input ↪ List Bool := encPair encLocationInput (encList encPointMass)

abbrev Prepared := (Geom × ℕ) × List PointMass
def encPrepared : Prepared ↪ List Bool :=
  encPair (encPair encGeom encUnary) (encList encPointMass)

def prepare (p : Input) : Prepared :=
  ((geometry p.1,maskBudget p.1.1),p.2)

theorem prepare_polytime : ComputableInPolyTime prepare inputEncoding encPrepared := by
  let a : ComputableInPolyTime (Prod.fst : Input → LocationInput) inputEncoding encLocationInput :=
    fst encLocationInput (encList encPointMass)
  let b : ComputableInPolyTime (Prod.snd : Input → List PointMass) inputEncoding (encList encPointMass) :=
    snd encLocationInput (encList encPointMass)
  let g : ComputableInPolyTime (fun p : Input => geometry p.1) inputEncoding encGeom :=
    geometry_polytime.comp a
  let n : ComputableInPolyTime (fun p : Input => p.1.1) inputEncoding encUnary := a.fst'
  let q : ComputableInPolyTime (fun p : Input => maskBudget p.1.1) inputEncoding encUnary :=
    maskBudget_polytime.comp n
  exact (g.prod q).prod b

#print axioms prepare_polytime

def preparedDraws (p : Prepared) : List Occurrence :=
  NativeCVYDrawOccurrences.draws (countsOf p.1.1,p.2)

theorem preparedDraws_polytime : ComputableInPolyTime preparedDraws encPrepared (encList encOccurrence) := by
  let h : ComputableInPolyTime (Prod.fst : Prepared → Geom × ℕ) encPrepared (encPair encGeom encUnary) :=
    fst (encPair encGeom encUnary) (encList encPointMass)
  let w : ComputableInPolyTime (Prod.snd : Prepared → List PointMass) encPrepared (encList encPointMass) :=
    snd (encPair encGeom encUnary) (encList encPointMass)
  let g : ComputableInPolyTime (fun p : Prepared => p.1.1) encPrepared encGeom := h.fst'
  let c := countsOf_polytime.comp g
  exact NativeCVYDrawOccurrences.draws_polytime.comp (c.prod w)

end HaltingLCS.NativeCVYPrepared

#print axioms HaltingLCS.NativeCVYPrepared.prepare_polytime
#print axioms HaltingLCS.NativeCVYPrepared.preparedDraws_polytime
