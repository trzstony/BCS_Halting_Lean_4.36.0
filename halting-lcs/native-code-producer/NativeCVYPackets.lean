import NativeCVYExposureGeometry
import NativeCVYComparisonMaps
import Mathlib.Data.Nat.Pairing
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.BitString.Binary

/-! Numeric CVY packets from actual draw occurrences. Question IDs are
injective framed encodings of the visible questions, not of the draws.
In particular the optional hidden parameter never enters Alice's key. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false

namespace HaltingLCS.NativeCVYPackets

open Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeCVYDrawOccurrences
open HaltingLCS.NativeCVYExposureGeometry
open HaltingLCS.NativeCVYComparisonMaps (makePacket makePacket_polytime)
open HaltingLCS.NativeCodeFourierTickets (Packet encPacket)
open HaltingLCS.NativeRootMassArithmetic (Fraction encFrac)
open Papers.LowTotalDegree.ProjectionPCPFieldBitNativePointCode (nativePointCode nativePointCode_polytime)
open HaltingLCS.NativeKernelLinePower (powerEncoding)
open Papers.LowTotalDegree.ProjectionPCPFieldBitNativeColumns (fieldPEncoding)

abbrev AliceKey := Outer × (ℕ ⊕ (ℕ × ℕ))
abbrev BobKey := (Outer × ℕ) ⊕ (ℕ ⊕ ℕ)
abbrev RawTest := (AliceKey × BobKey) × (List Bool × Bool)

def encAliceKey : AliceKey ↪ List Bool :=
  encPair encOuter (encSum encUnary (encPair encUnary encUnary))
def encBobKey : BobKey ↪ List Bool :=
  encSum (encPair encOuter encNat) (encSum encNat encNat)
def encRawTest : RawTest ↪ List Bool :=
  encPair (encPair encAliceKey encBobKey) (encPair encBits encBool)


private def codeBits (w : List Bool) : ℕ := Nat.pair w.length (ofBits w)

private theorem codeBits_injective : Function.Injective codeBits := by
  intro a b h
  obtain ⟨hl,hv⟩ := Nat.pair_eq_pair.mp h
  apply Cslib.BitString.lsbValue_injective hl
  rw [Cslib.BitString.lsbValue_eq_foldr_bit, Cslib.BitString.lsbValue_eq_foldr_bit]
  exact hv

private def numericName {A : Type} (enc : A ↪ List Bool) (a : A) : ℕ :=
  codeBits (frame (enc a))

private theorem numericName_inj {A : Type} (enc : A ↪ List Bool) :
    Function.Injective (numericName enc) :=
  codeBits_injective.comp (frame_injective.comp enc.injective)

private theorem pair_polytime {A : Type} {enc : A ↪ List Bool} {f g : A → ℕ}
    (hf : ComputableInPolyTime f enc encNat) (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun x => Nat.pair (f x) (g x)) enc encNat := by
  unfold Nat.pair
  exact ite_decide (binary_lt' hf hg) (binary_add' (binary_mul' hg hg) hf)
    (binary_add' (binary_add' (binary_mul' hf hf) hf) hg)

private theorem numericName_polytime {A : Type} (enc : A ↪ List Bool) :
    ComputableInPolyTime (numericName enc) enc encNat :=
  (pair_polytime (unary_to_binary.comp length_bits) bitsToNat).comp (bitsFrame enc)

def aliceID := numericName encAliceKey
def bobID := numericName encBobKey
theorem aliceID_injective : Function.Injective aliceID := numericName_inj _
theorem bobID_injective : Function.Injective bobID := numericName_inj _
theorem aliceID_polytime : ComputableInPolyTime aliceID encAliceKey encNat :=
  numericName_polytime _
theorem bobID_polytime : ComputableInPolyTime bobID encBobKey encNat :=
  numericName_polytime _

/-- A public bit name has the same code from all CVY and kernel-side
uses, with the right/right tags supplied here rather than inferred from
any draw label. -/
def bobBitID (i : ℕ) : ℕ := bobID (.inr (.inr i))

theorem bobBitID_polytime : ComputableInPolyTime bobBitID encNat encNat :=
  bobID_polytime.comp ((sumInr (encPair encOuter encNat) (encSum encNat encNat)).comp
    (sumInr encNat encNat))

theorem bobBitID_injective : Function.Injective bobBitID :=
  bobID_injective.comp (Sum.inr_injective.comp Sum.inr_injective)

abbrev OrdinaryInput := Geom × (Outer × (ℕ × ℕ))
def encOrdinaryInput : OrdinaryInput ↪ List Bool :=
  encPair encGeom (encPair encOuter (encPair encUnary encUnary))

def ordinaryTest (p : OrdinaryInput) : RawTest :=
  let j := p.2.1
  let l := p.2.2.1
  let u := p.2.2.2
  (((j,.inl l),.inl (j,nativePointCode (ordinaryInnerPoint (p.1,l,u)))),
    (scalarAt (p.1,u),false))

theorem ordinaryTest_polytime : ComputableInPolyTime ordinaryTest encOrdinaryInput encRawTest := by
  have g := fst encGeom (encPair encOuter (encPair encUnary encUnary))
  have h := snd encGeom (encPair encOuter (encPair encUnary encUnary))
  have j := h.fst'
  have l := h.snd'.fst'
  have u := h.snd'.snd'
  have a := j.prod ((sumInl encUnary (encPair encUnary encUnary)).comp l)
  have b := (sumInl (encPair encOuter encNat) (encSum encNat encNat)).comp
    (j.prod (nativePointCode_polytime.comp (ordinaryInnerPoint_polytime.comp (g.prod (l.prod u)))))
  exact (a.prod b).prod ((scalarAt_polytime.comp (g.prod u)).prod (const (encOut := encBool) false))

abbrev HiddenInput := Geom × (Outer × (ℕ × ℕ × ℕ))
def encHiddenInput : HiddenInput ↪ List Bool :=
  encPair encGeom (encPair encOuter (encPair encUnary (encPair encUnary encUnary)))

def hiddenTest (p : HiddenInput) : RawTest :=
  let j := p.2.1
  let t := p.2.2.1
  let z := p.2.2.2.1
  let u := p.2.2.2.2
  (((j,.inr (t,z)),.inl (j,nativePointCode (hiddenProbePoint (p.1,t,z,u)))),
    (scalarAt (p.1,u),false))

theorem hiddenTest_polytime : ComputableInPolyTime hiddenTest encHiddenInput encRawTest := by
  have g := fst encGeom (encPair encOuter (encPair encUnary (encPair encUnary encUnary)))
  have h := snd encGeom (encPair encOuter (encPair encUnary (encPair encUnary encUnary)))
  have j := h.fst'
  have t := h.snd'.fst'
  have z := h.snd'.snd'.fst'
  have u := h.snd'.snd'.snd'
  have a := j.prod ((sumInr encUnary (encPair encUnary encUnary)).comp (t.prod z))
  have b := (sumInl (encPair encOuter encNat) (encSum encNat encNat)).comp
    (j.prod (nativePointCode_polytime.comp (hiddenProbePoint_polytime.comp (g.prod (t.prod (z.prod u))))))
  exact (a.prod b).prod ((scalarAt_polytime.comp (g.prod u)).prod (const (encOut := encBool) false))

abbrev DirectInput := Geom × (Outer × (ℕ × ℕ))
def encDirectInput : DirectInput ↪ List Bool := encOrdinaryInput
def encBobBit : (BobKey × Bool) ↪ List Bool := encPair encBobKey encBool

def directOrdinary (p : DirectInput) (l : ℕ) : BobKey × Bool :=
  (.inr (.inl (nativePointCode (ordinaryOuterPoint (p.1,l,p.2.2.1)))),false)

def directPointed (p : DirectInput) (iv : ℕ × ℕ) : BobKey × Bool :=
  if p.2.2.1 = 0 then (.inr (.inr iv.1),true)
  else (.inr (.inl (nativePointCode (pointedOuterPoint (p.1,iv,p.2.2.1)))),false)

def directBob (p : DirectInput) : BobKey × Bool :=
  p.2.1.elim (directOrdinary p) (directPointed p)

theorem directBob_polytime : ComputableInPolyTime directBob encDirectInput encBobBit := by
  have h := snd encGeom (encPair encOuter (encPair encUnary encUnary))
  · apply sumElimWithInput (value := fun p : DirectInput => p.2.1) (left := directOrdinary) (right := directPointed)
      h.fst'
    · have p := fst encDirectInput encUnary
      have l := snd encDirectInput encUnary
      have c := nativePointCode_polytime.comp (ordinaryOuterPoint_polytime.comp
        (p.fst'.prod (l.prod p.snd'.snd'.fst')))
      exact ((sumInr (encPair encOuter encNat) (encSum encNat encNat)).comp
        ((sumInl encNat encNat).comp c)).prod (const (encOut := encBool) false)
    · have p := fst encDirectInput (encPair encNat encUnary)
      have iv := snd encDirectInput (encPair encNat encUnary)
      have t := p.snd'.snd'.fst'
      have bt := ((sumInr (encPair encOuter encNat) (encSum encNat encNat)).comp
        ((sumInr encNat encNat).comp iv.fst')).prod (const (encOut := encBool) true)
      have c := nativePointCode_polytime.comp (pointedOuterPoint_polytime.comp
        (p.fst'.prod (iv.prod t)))
      have bf := ((sumInr (encPair encOuter encNat) (encSum encNat encNat)).comp
        ((sumInl encNat encNat).comp c)).prod (const (encOut := encBool) false)
      exact ite_decide (decide_eq' t (const 0)) bt bf

def directTest (p : DirectInput) : RawTest :=
  let a : AliceKey := (p.2.1,.inr p.2.2)
  let b := directBob p
  ((a,b.1),(List.replicate (fieldParams p.1).1 false,b.2))

theorem directTest_polytime : ComputableInPolyTime directTest encDirectInput encRawTest := by
  have g := fst encGeom (encPair encOuter (encPair encUnary encUnary))
  have h := snd encGeom (encPair encOuter (encPair encUnary encUnary))
  have a := h.fst'.prod ((sumInr encUnary (encPair encUnary encUnary)).comp h.snd')
  have hzero := (bitsReplicate false).comp g.fst'.fst'.fst'.fst'
  exact (a.prod directBob_polytime.fst').prod (hzero.prod directBob_polytime.snd')

abbrev ProbeInput := Geom × (Outer × (ℕ × ℕ × Option ℕ))
def encProbeInput : ProbeInput ↪ List Bool :=
  encPair encGeom (encPair encOuter (encPair encUnary (encPair encUnary (encOption encUnary))))

def probeTest (p : ProbeInput) : RawTest :=
  p.2.2.2.2.elim
    (directTest (p.1,p.2.1,p.2.2.1,p.2.2.2.1))
    (fun u => hiddenTest (p.1,p.2.1,p.2.2.1,p.2.2.2.1,u))

theorem probeTest_polytime : ComputableInPolyTime probeTest encProbeInput encRawTest := by
  let tail := encPair encOuter (encPair encUnary (encPair encUnary (encOption encUnary)))
  have g := fst encGeom tail
  have h := snd encGeom tail
  have hd := directTest_polytime.comp (g.prod (h.fst'.prod (h.snd'.fst'.prod h.snd'.snd'.fst')))
  have a := fst encProbeInput encUnary
  have u := snd encProbeInput encUnary
  have hh := hiddenTest_polytime.comp ((g.comp a).prod ((h.fst'.comp a).prod
    ((h.snd'.fst'.comp a).prod ((h.snd'.snd'.fst'.comp a).prod u))))
  exact optionElimWithInput (value := fun p : ProbeInput => p.2.2.2.2)
    (body := fun p u => hiddenTest (p.1,p.2.1,p.2.2.1,p.2.2.2.1,u)) h.snd'.snd'.snd' hd hh

abbrev ExposeInput := Geom × (Outer × Local)
def encExposeInput : ExposeInput ↪ List Bool := encPair encGeom (encPair encOuter encLocal)

def expose (p : ExposeInput) : RawTest :=
  p.2.2.elim (fun q => ordinaryTest (p.1,p.2.1,q)) (fun q => probeTest (p.1,p.2.1,q))

theorem expose_polytime : ComputableInPolyTime expose encExposeInput encRawTest := by
  have g := fst encGeom (encPair encOuter encLocal)
  have h := snd encGeom (encPair encOuter encLocal)
  have al := fst encExposeInput (encPair encUnary encUnary)
  have bl := snd encExposeInput (encPair encUnary encUnary)
  have ar := fst encExposeInput (encPair encUnary (encPair encUnary (encOption encUnary)))
  have br := snd encExposeInput (encPair encUnary (encPair encUnary (encOption encUnary)))
  exact sumElimWithInput (value := fun p : ExposeInput => p.2.2)
    (left := fun p q => ordinaryTest (p.1,p.2.1,q))
    (right := fun p q => probeTest (p.1,p.2.1,q)) h.snd'
    (ordinaryTest_polytime.comp ((g.comp al).prod ((h.fst'.comp al).prod bl)))
    (probeTest_polytime.comp ((g.comp ar).prod ((h.fst'.comp ar).prod br)))

abbrev PacketInput := (Geom × ℕ) × Occurrence
def encPacketInput : PacketInput ↪ List Bool := encPair (encPair encGeom encUnary) encOccurrence

def packetFor (p : PacketInput) : Packet :=
  let e := expose (p.1.1,p.2.1)
  makePacket ((aliceID e.1.1,bobID e.1.2),p.1.2,
    ((fieldParams p.1.1,e.2.1),innerDim p.1.1),e.2.2,p.2.2)

theorem packetFor_polytime : ComputableInPolyTime packetFor encPacketInput encPacket := by
  have h := fst (encPair encGeom encUnary) encOccurrence
  have r := snd (encPair encGeom encUnary) encOccurrence
  have g := h.fst'
  have e := expose_polytime.comp (g.prod r.fst')
  have a := (numericName_polytime encAliceKey).comp e.fst'.fst'
  have b := (numericName_polytime encBobKey).comp e.fst'.snd'
  have pow := (g.fst'.fst'.fst'.prod e.snd'.fst').prod g.fst'.fst'.snd'
  exact makePacket_polytime.comp ((a.prod b).prod (h.snd'.prod (pow.prod (e.snd'.snd'.prod r.snd'))))

theorem packetFor_exact_mass (p : PacketInput) : (packetFor p).2.2.2 = p.2.2 := rfl

end HaltingLCS.NativeCVYPackets

#print axioms HaltingLCS.NativeCVYPackets.packetFor_polytime
#print axioms HaltingLCS.NativeCVYPackets.packetFor_exact_mass
#print axioms HaltingLCS.NativeCVYPackets.aliceID_injective
#print axioms HaltingLCS.NativeCVYPackets.bobID_injective

#print axioms HaltingLCS.NativeCVYPackets.aliceID_polytime
#print axioms HaltingLCS.NativeCVYPackets.bobID_polytime
#print axioms HaltingLCS.NativeCVYPackets.bobBitID_polytime
