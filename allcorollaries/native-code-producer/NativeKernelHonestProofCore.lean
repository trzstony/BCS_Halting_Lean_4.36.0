import NativeKernelHonestTag
import NativeKernelLineReadout

/-! Native evaluation of one named first-layer proof bit, from the raw
check matrix and codeword bits. The point includes its arbitrary tag; the
mask stays the original field-element name. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

namespace HaltingLCS.NativeKernelHonestProofCore

open Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting
open Tuple CVY HaltingLCSKernelSampler HaltingLCSCodeView
open HaltingLCS.NativeConcreteKernel HaltingLCS.NativeConcreteKernelSetup
open HaltingLCS.NativeFieldMasks HaltingLCS.NativeBinarySelection
open HaltingLCS.NativeCoefficientRows
open ProjectionPCPFieldBitNativeCodec ProjectionPCPFieldBitNativeFieldLabel

abbrev Core := NativeKernelPaddedInterpolation.Input
abbrev Input := Core × (Row × (List Bool × List Bool))
def inputEncoding : Input ↪ List Bool :=
  encPair NativeKernelPaddedInterpolation.encInput (encPair encBits (encPair encBits encBits))

abbrev SliceInput := Core × Row
abbrev SliceWords := List (List Bool)
def sliceEncoding : SliceInput ↪ List Bool :=
  encPair NativeKernelPaddedInterpolation.encInput encBits

variable (sliceValues : SliceInput → SliceWords)

def proofWord (p : Input) : List Bool :=
  NativeKernelHonestTag.tagWord (p.1,p.2.2.1,sliceValues (p.1,p.2.1))

theorem proofWord_polytime
    (hs : ComputableInPolyTime sliceValues sliceEncoding (encList encBits)) :
    ComputableInPolyTime (proofWord sliceValues) inputEncoding encBits := by
  let p := fst NativeKernelPaddedInterpolation.encInput (encPair encBits (encPair encBits encBits))
  let a := snd NativeKernelPaddedInterpolation.encInput (encPair encBits (encPair encBits encBits))
  exact NativeKernelHonestTag.tagWord_polytime.comp (p.prod (a.snd'.fst'.prod
    (hs.comp (p.prod a.fst'))))

def proofBit (p : Input) : Bool :=
  (nativeBinaryFieldMul (p.1.1.2,p.2.2.2,proofWord sliceValues p)).headD false

theorem proofBit_polytime
    (hs : ComputableInPolyTime sliceValues sliceEncoding (encList encBits)) :
    ComputableInPolyTime (proofBit sliceValues) inputEncoding encBool := by
  let p := fst NativeKernelPaddedInterpolation.encInput (encPair encBits (encPair encBits encBits))
  let a := snd NativeKernelPaddedInterpolation.encInput (encPair encBits (encPair encBits encBits))
  exact (headD (encA := encBool) (encL := encBits) false).comp
    (nativeBinaryFieldMul_polytime.comp (p.fst'.snd'.prod (a.snd'.snd'.prod (proofWord_polytime sliceValues hs))))

abbrev NamedInput := NativeKernelPaddedInterpolation.FieldParams ×
  (ℕ × (ℕ × (ℕ × (List Row × (Row × (List (List Bool) × List Bool))))))
def namedEncoding : NamedInput ↪ List Bool :=
  encPair NativeKernelPaddedInterpolation.encFieldParams
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair eRows
      (encPair encBits (encPair eRows encBits))))))

def splitName (p : NamedInput) : Input :=
  let ⟨f,n,h,m,mat,bits,point,mask⟩ := p
  ((f,n,h,m,mat,point.tail),(bits,point.headD [],mask))

theorem splitName_polytime : ComputableInPolyTime splitName namedEncoding inputEncoding := by
  have p : ComputableInPolyTime (id : NamedInput → NamedInput) namedEncoding namedEncoding := id'
  have q := p.snd'.snd'.snd'.snd'
  have point := q.snd'.snd'.fst'
  have tail := (listTail encBits).comp point
  have head := (headD (encA := encBits) (encL := encList encBits) []).comp point
  exact (p.fst'.prod (p.snd'.fst'.prod (p.snd'.snd'.fst'.prod (p.snd'.snd'.snd'.fst'.prod
    (q.fst'.prod tail))))).prod (q.snd'.fst'.prod (head.prod q.snd'.snd'.snd'))

def namedProofWord : NamedInput → List Bool := proofWord sliceValues ∘ splitName

theorem namedProofWord_polytime
    (hs : ComputableInPolyTime sliceValues sliceEncoding (encList encBits)) :
    ComputableInPolyTime (namedProofWord sliceValues) namedEncoding encBits :=
  (proofWord_polytime sliceValues hs).comp splitName_polytime

def namedProofBit : NamedInput → Bool := proofBit sliceValues ∘ splitName

theorem namedProofBit_polytime
    (hs : ComputableInPolyTime sliceValues sliceEncoding (encList encBits)) :
    ComputableInPolyTime (namedProofBit sliceValues) namedEncoding encBool :=
  (proofBit_polytime sliceValues hs).comp splitName_polytime

noncomputable section

local notation "Bit" => ZMod 2
attribute [local instance] HaltingLCS.NativeConcreteKernel.nativeFintype
  HaltingLCS.NativeConcreteKernel.nativeDecEq

variable {n : ℕ} (S : Selected n) (mat : List Row) (bits : Row)
local notation "k₀" => fieldWidth (kernelTarget n)
local notation "h₀" => Chosen.gridSide n
local notation "m₀" => Chosen.gridDimension n
local notation "Q" => K S.modulus
local notation "D₀" => actual S mat

local instance : Fact (Irreducible (Modulus S.modulus)) := ⟨S.irreducible⟩
local instance : Fact (Modulus S.modulus).Monic := ⟨S.monic⟩
local instance : Fact ((Modulus S.modulus).natDegree = k₀) := ⟨S.degree⟩

def fromActual (tag mask : Q) (u v : Pt Q m₀) : Input :=
  (NativeKernelPaddedInterpolation.fromActual S mat (Fin.addCases u v),
    bits,wire S.modulus tag,wire S.modulus mask)

def honestValue (z : Pt Q ((m₀+m₀)+1)) : Q :=
  MvPolynomial.eval z
    (honestPolynomial (D₀).grid (D₀).gamma (D₀).row (D₀).col (D₀).matrix (rowVec n bits))

def SliceExact : Prop :=
  ∀ u v : Pt Q m₀,
    sliceValues (NativeKernelPaddedInterpolation.fromActual S mat (Fin.addCases u v),bits) =
      List.ofFn (wire S.modulus ∘ NativeKernelHonestTag.actualSlices S mat u v (rowVec n bits))

theorem proofWord_exact (hs : SliceExact sliceValues S mat bits) (tag mask : Q) (u v : Pt Q m₀) :
    proofWord sliceValues (fromActual S mat bits tag mask u v) =
      wire S.modulus (honestValue S mat bits (tagged tag u v)) := by
  change NativeKernelHonestTag.tagWord (NativeKernelPaddedInterpolation.fromActual S mat
    (Fin.addCases u v),wire S.modulus tag,
    sliceValues (NativeKernelPaddedInterpolation.fromActual S mat (Fin.addCases u v),bits)) = _
  rw [hs u v]
  exact NativeKernelHonestTag.honestTag_exact S mat tag u v (rowVec n bits)

private theorem headWire (y : Q) :
    (wire S.modulus y).headD false = binaryRead (lambda S.modulus (fieldWidth_pos _) y) := by
  change (residueBoolWord (residueEncode S.modulus S.monic S.degree y)).headD false = _
  rw [HaltingLCS.NativeKernelLineReadout.constant_readout S.modulus (fieldWidth_pos _),residueDecode_encode]

theorem proofBit_exact (hs : SliceExact sliceValues S mat bits) (tag mask : Q) (u v : Pt Q m₀) :
    proofBit sliceValues (fromActual S mat bits tag mask u v) =
      binaryRead (typedProof ((D₀).honestTable (rowVec n bits)) (tagged tag u v) mask) := by
  unfold proofBit
  rw [proofWord_exact sliceValues S mat bits hs tag mask u v]
  change (nativeBinaryFieldMul (residueBoolWord S.modulus,wire S.modulus mask,
    wire S.modulus (honestValue S mat bits (tagged tag u v)))).headD false = _
  rw [NativeKernelPaddedInterpolation.wire_mul,headWire S,honestTable_proof]
  rfl

def forName (z : Pt Q ((m₀+m₀)+1)) (mask : Q) : NamedInput :=
  ((k₀,residueBoolWord S.modulus),n,h₀,m₀,mat,bits,List.ofFn (wire S.modulus ∘ z),wire S.modulus mask)

private theorem split_tagged (tag mask : Q) (u v : Pt Q m₀) :
    splitName (forName S mat bits (tagged tag u v) mask) = fromActual S mat bits tag mask u v := by
  have h :
      List.ofFn (wire S.modulus ∘ tagged tag u v) =
        wire S.modulus tag :: List.ofFn (wire S.modulus ∘ Fin.addCases u v) := by
    rw [List.ofFn_succ]
    rfl
  unfold splitName forName
  rw [h]
  rfl

private def rowPoint (z : Pt Q ((m₀+m₀)+1)) : Pt Q m₀ := fun j => z (j.castAdd m₀).succ
private def colPoint (z : Pt Q ((m₀+m₀)+1)) : Pt Q m₀ := fun j => z (j.natAdd m₀).succ

private theorem tagged_eta (z : Pt Q ((m₀+m₀)+1)) :
    z = tagged (z 0) (rowPoint S z) (colPoint S z) := by
  funext i
  refine Fin.cases ?_ (fun t => ?_) i
  · rfl
  · change z t.succ = Fin.addCases (rowPoint S z) (colPoint S z) t
    refine Fin.addCases (motive := fun t =>
      z t.succ = Fin.addCases (rowPoint S z) (colPoint S z) t) ?_ ?_ t
    · intro j
      rw [Fin.addCases_left]
      rfl
    · intro j
      rw [Fin.addCases_right]
      rfl

private theorem splitName_actual (z : Pt Q ((m₀+m₀)+1)) (mask : Q) :
    splitName (forName S mat bits z mask) =
      fromActual S mat bits (z 0) mask (rowPoint S z) (colPoint S z) :=
  (congrArg (fun a => splitName (forName S mat bits a mask)) (tagged_eta S z)).trans
    (split_tagged S mat bits (z 0) mask (rowPoint S z) (colPoint S z))

/-- Native field evaluation on every real named point, not only points on
the discrete tag grid or at the designated honest constraint nodes. -/
theorem namedProofWord_exact (hs : SliceExact sliceValues S mat bits) (z : Pt Q ((m₀+m₀)+1)) (mask : Q) :
    namedProofWord sliceValues (forName S mat bits z mask) = wire S.modulus (honestValue S mat bits z) := by
  unfold namedProofWord
  rw [Function.comp_apply,splitName_actual,proofWord_exact sliceValues S mat bits hs]
  exact congrArg (fun t => wire S.modulus (honestValue S mat bits t)) (tagged_eta S z).symm

theorem namedProofBit_exact (hs : SliceExact sliceValues S mat bits) (z : Pt Q ((m₀+m₀)+1)) (mask : Q) :
    namedProofBit sliceValues (forName S mat bits z mask) =
      binaryRead (typedProof ((D₀).honestTable (rowVec n bits)) z mask) := by
  unfold namedProofBit
  rw [Function.comp_apply,splitName_actual,proofBit_exact sliceValues S mat bits hs]
  exact congrArg (fun t => binaryRead (typedProof ((D₀).honestTable (rowVec n bits)) t mask))
    (tagged_eta S z).symm

end
end HaltingLCS.NativeKernelHonestProofCore

#print axioms HaltingLCS.NativeKernelHonestProofCore.namedProofBit_polytime
#print axioms HaltingLCS.NativeKernelHonestProofCore.namedProofBit_exact

#print axioms HaltingLCS.NativeKernelHonestProofCore.namedProofWord_polytime
#print axioms HaltingLCS.NativeKernelHonestProofCore.namedProofWord_exact
