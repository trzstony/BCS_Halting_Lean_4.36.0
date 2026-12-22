import NativeCVYHonestAnswers

/-! Apply the actual native honest answers to the chosen raw binary basis
vectors, and pass their ordered answer rows to the same dual-character
catalogue used by the verifier's Fourier comparison packets. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 2000

namespace HaltingLCS.NativeCVYHonestCatalogue

open Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeCVYHonestAnswers
open HaltingLCS.NativeCVYPackets HaltingLCS.NativeCVYExposureGeometry
open HaltingLCS.NativeCVYDrawOccurrences (encOuter)
open NativeKernelPaddedInterpolation (Word Words encWords)


abbrev Question := ℕ × (ℕ × (Bool × (ℕ × List (List Bool))))

def encQuestion : Question ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encBool (encPair encNat (encList encBits))))

attribute [local irreducible] aliceAnswer bobAnswer aliceID bobID

abbrev Key := AliceKey ⊕ BobKey
def encKey : Key ↪ List Bool := encSum encAliceKey encBobKey
def encStates : List State ↪ List Bool := encList encState

abbrev PerAnswer := State × Key
def encPerAnswer : PerAnswer ↪ List Bool := encPair encState encKey

def answer (p : PerAnswer) : Word :=
  p.2.elim (fun a => aliceAnswer (p.1,a)) (fun b => bobAnswer (p.1,b))

theorem answer_polytime : ComputableInPolyTime answer encPerAnswer encBits := by
  let z := fst encState encKey
  exact sumElimWithInput (value := Prod.snd)
    (left := fun p a => aliceAnswer (p.1,a)) (right := fun p b => bobAnswer (p.1,b))
    (snd encState encKey)
    (aliceAnswer_polytime.comp ((z.comp (fst encPerAnswer encAliceKey)).prod (snd encPerAnswer encAliceKey)))
    (bobAnswer_polytime.comp ((z.comp (fst encPerAnswer encBobKey)).prod (snd encPerAnswer encBobKey)))

def rows (p : List State × Key) : Words := p.1.map (fun s => answer (s,p.2))

theorem rows_polytime : ComputableInPolyTime rows (encPair encStates encKey) encWords := by
  let e := encPair encStates encKey
  have h := (snd encStates encKey).comp (fst e encState)
  exact mapWithInput (f := fun p s => answer (s,p.2)) (fst encStates encKey)
    (answer_polytime.comp ((snd e encState).prod h))


theorem rows_exact (states : List State) (key : Key) (i : Fin states.length) :
    (rows (states,key)).getD i.val [] = answer (states.get i,key) := by
  rw [List.getD_eq_getElem _ _ (by simp [rows])]
  simp [rows,List.get_eq_getElem]

abbrev Common := (Geom × ℕ) × List State
def encCommon : Common ↪ List Bool := encPair (encPair encGeom encUnary) encStates
abbrev Request := Common × Key
def encRequest : Request ↪ List Bool := encPair encCommon encKey

private def fieldWidthOf (g : Geom) : ℕ := (fieldParams g).1
private theorem fieldWidthOf_polytime : ComputableInPolyTime fieldWidthOf encGeom encUnary := by
  let g : ComputableInPolyTime (id : Geom → Geom) encGeom encGeom := id'
  exact g.fst'.fst'.fst'.fst'

private def rightWidth (p : Geom × (ℕ ⊕ ℕ)) : ℕ :=
  p.2.elim (fun _ => fieldWidthOf p.1) (fun _ => 1)
private theorem rightWidth_polytime :
    ComputableInPolyTime rightWidth (encPair encGeom (encSum encNat encNat)) encUnary := by
  let e := encPair encGeom (encSum encNat encNat)
  let g := fst encGeom (encSum encNat encNat)
  exact sumElimWithInput (value := Prod.snd) (left := fun p _ => fieldWidthOf p.1)
    (right := fun _ _ => 1) (snd encGeom (encSum encNat encNat))
    (fieldWidthOf_polytime.comp (g.comp (fst e encNat))) (const 1)


def bobWidth (p : Geom × BobKey) : ℕ :=
  p.2.elim (fun _ => fieldWidthOf p.1) (fun q => rightWidth (p.1,q))

theorem bobWidth_polytime :
    ComputableInPolyTime bobWidth (encPair encGeom encBobKey) encUnary := by
  let B := encPair encOuter encNat
  let C := encSum encNat encNat
  let e := encPair encGeom encBobKey
  let g := fst encGeom encBobKey
  unfold bobWidth
  exact sumElimWithInput (value := Prod.snd) (left := fun p _ => fieldWidthOf p.1)
    (right := fun p q => rightWidth (p.1,q)) (snd encGeom encBobKey)
    (fieldWidthOf_polytime.comp (g.comp (fst e B)))
    (rightWidth_polytime.comp ((g.comp (fst e C)).prod (snd e C)))

def aliceQuestion (p : Common × AliceKey) : Question :=
  let g := p.1.1.1
  (p.1.1.2,(innerDim g + 1) * fieldWidthOf g,false,2 * aliceID p.2,
    rows (p.1.2,.inl p.2))


theorem aliceQuestion_polytime :
    ComputableInPolyTime aliceQuestion (encPair encCommon encAliceKey) encQuestion := by
  let c := fst encCommon encAliceKey
  let k := snd encCommon encAliceKey
  let g := c.fst'.fst'
  have hw := unary_mul' (unary_add' g.fst'.fst'.snd' (const 1)) (fieldWidthOf_polytime.comp g)
  have h := rows_polytime.comp
    (c.snd'.prod ((sumInl encAliceKey encBobKey).comp k))
  exact c.fst'.snd'.prod (hw.prod ((const false).prod
    ((binary_mul' (const 2) (aliceID_polytime.comp k)).prod h)))

def bobQuestion (p : Common × BobKey) : Question :=
  (p.1.1.2,bobWidth (p.1.1.1,p.2),true,bobID p.2,rows (p.1.2,.inr p.2))

theorem bobQuestion_polytime :
    ComputableInPolyTime bobQuestion (encPair encCommon encBobKey) encQuestion := by
  let c := fst encCommon encBobKey
  let k := snd encCommon encBobKey
  have h := rows_polytime.comp (c.snd'.prod ((sumInr encAliceKey encBobKey).comp k))
  exact c.fst'.snd'.prod ((bobWidth_polytime.comp (c.fst'.fst'.prod k)).prod
    ((const true).prod ((bobID_polytime.comp k).prod h)))

def question (p : Request) : Question :=
  p.2.elim (fun a => aliceQuestion (p.1,a)) (fun b => bobQuestion (p.1,b))

theorem question_polytime : ComputableInPolyTime question encRequest encQuestion := by
  let c := fst encCommon encKey
  exact sumElimWithInput (value := Prod.snd)
    (left := fun p a => aliceQuestion (p.1,a)) (right := fun p b => bobQuestion (p.1,b))
    (snd encCommon encKey)
    (aliceQuestion_polytime.comp ((c.comp (fst encRequest encAliceKey)).prod (snd encRequest encAliceKey)))
    (bobQuestion_polytime.comp ((c.comp (fst encRequest encBobKey)).prod (snd encRequest encBobKey)))


end HaltingLCS.NativeCVYHonestCatalogue

#print axioms HaltingLCS.NativeCVYHonestCatalogue.question_polytime
