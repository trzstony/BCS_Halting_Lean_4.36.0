import NativeCodeFourierTickets
import NativeKernelLineReadout
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-! CVY comparison maps computed from the chosen native field, rather
than supplied as matrices. Scalar checks evaluate at the private
parameter. Bit checks use the chosen constant-residue coordinate of the
zero-parameter evaluation. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace HaltingLCS.NativeCVYComparisonMaps

open Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeCodeFourierTickets
open HaltingLCS.NativeRootMassArithmetic (Fraction encFrac)
open Papers.LowTotalDegree ProjectionPCPFieldBitNativeColumns
open HaltingLCS.NativeKernelLinePower
open Cslib.BitString (listSingles)

def scalarMaps (p : PowerInput) : Matrices :=
  (nativeEvalColumns p,listSingles p.1.1.1)

theorem scalarMaps_polytime : ComputableInPolyTime scalarMaps powerEncoding encMatrices := by
  have h : ComputableInPolyTime (id : PowerInput → PowerInput) powerEncoding powerEncoding := id'
  exact nativeEvalColumns_polytime.prod (bitsSingles.comp h.fst'.fst'.fst')

def zeroPower (p : PowerInput) : PowerInput :=
  ((p.1.1,List.replicate p.1.1.1 false),p.2)

theorem zeroPower_polytime : ComputableInPolyTime zeroPower powerEncoding powerEncoding := by
  have h : ComputableInPolyTime (id : PowerInput → PowerInput) powerEncoding powerEncoding := id'
  exact (h.fst'.fst'.prod ((bitsReplicate false).comp h.fst'.fst'.fst')).prod h.snd'

def bitMaps (p : PowerInput) : Matrices :=
  ((nativeEvalColumns (zeroPower p)).map fun r => [r.headD false],[[true]])

theorem bitMaps_polytime : ComputableInPolyTime bitMaps powerEncoding encMatrices := by
  have h : ComputableInPolyTime (fun x : PowerInput × List Bool => [x.2.headD false])
      (encPair powerEncoding encBits) encBits :=
    listToBits.comp (((headD (encA := encBool) (encL := encBits) false).comp
      (snd powerEncoding encBits)).cons' (const []))
  exact (mapWithInput (nativeEvalColumns_polytime.comp zeroPower_polytime) h).prod (const [[true]])

abbrev CVYCompared := Questions × (ℕ × (PowerInput × (Bool × Fraction)))
def encCompared : CVYCompared ↪ List Bool :=
  encPair encQuestions (encPair encUnary (encPair powerEncoding (encPair encBool encFrac)))

def makePacket (p : CVYCompared) : Packet :=
  let ⟨questions,budget,pow,bit,w⟩ := p
  let t := if bit then 1 else pow.1.1.1
  (questions,(budget,t,(pow.2+1) * pow.1.1.1,t),(if bit then bitMaps pow else scalarMaps pow),w)

theorem makePacket_polytime : ComputableInPolyTime makePacket encCompared encPacket := by
  have h : ComputableInPolyTime (id : CVYCompared → CVYCompared) encCompared encCompared := id'
  have hp := h.snd'.snd'.fst'
  have ht := h.snd'.snd'.snd'.fst'
  have he := hp.fst'.fst'.fst'
  have hs := unary_add' hp.snd' (const 1)
  have hk := ht.ite (const 1) he
  have hmat := ht.ite (bitMaps_polytime.comp hp) (scalarMaps_polytime.comp hp)
  exact h.fst'.prod ((h.snd'.fst'.prod (hk.prod ((unary_mul' hs he).prod hk))).prod
    (hmat.prod h.snd'.snd'.snd'.snd'))

theorem makePacket_questions (p : CVYCompared) : (makePacket p).1 = p.1 := rfl

noncomputable section

open Papers.LowTotalDegree.BCSHalting CVY HaltingLCSKernelSampler Tuple
open ProjectionPCPFieldBitNativeCodec ProjectionPCPFieldBitNativeFieldLabel
open HaltingLCS.NativeConcreteKernel HaltingLCS.NativeKernelLineReadout

variable {k : ℕ} (M : Vector Bit (k+1))
variable [Fact (Irreducible (Modulus M))] [Fact (Modulus M).Monic] [Fact ((Modulus M).natDegree = k)]


private theorem column_wire (hk : 0 < k) (t : K M) (n : ℕ) (i : Fin k) :
    let hm : (Modulus M).Monic := Fact.out
    let hd : (Modulus M).natDegree = k := Fact.out
    residueBoolWord (residueMul M (basisVector i) (residuePower M (residueEncode M hm hd t) n)) =
      wire M (residueDecode M (basisVector i) * t^n) := by
  let hm : (Modulus M).Monic := Fact.out
  let hdn : (Modulus M).natDegree = k := Fact.out
  have hLead := hm.coeff_natDegree
  rw [hdn, polynomialFromWire_coeff, wireCoeff, dite_eq_left (Nat.lt_succ_self _)] at hLead
  have hd : (Modulus M).degree = k := (Polynomial.degree_eq_natDegree hm.ne_zero).trans
    (congrArg (fun x : ℕ => (x : WithBot ℕ)) hdn)
  let z := residueMul M (basisVector i) (residuePower M (residueEncode M hm hdn t) n)
  have hz : residueDecode M z = residueDecode M (basisVector i) * t^n := by
    dsimp only [z]
    rw [residueMul_decode M _ _ hLead hm hd, residuePower_decode M _ hk hLead hm hd,
      residueDecode_encode]
  change residueBoolWord z = _
  calc
    _ = wire M (residueDecode M z) :=
      congrArg residueBoolWord (residueEncode_decode M hm hdn z).symm
    _ = _ := congrArg (wire M) hz

theorem scalarMaps_exact (hk : 0 < k) (t : K M) (d : ℕ) :
    scalarMaps (((k,residueBoolWord M),wire M t),d) =
      ((List.ofFn fun j : Fin (d+1) => List.ofFn fun i : Fin k =>
        wire M (residueDecode M (basisVector i) * t^j.val)).flatten,listSingles k) := by
  have hm : (Modulus M).Monic := Fact.out
  have hdn : (Modulus M).natDegree = k := Fact.out
  change (nativeEvalColumns (((k,residueBoolWord M),residueBoolWord (residueEncode M hm hdn t)),d),listSingles k) = _
  apply congrArg (fun L => (L,listSingles k))
  rw [nativeEvalColumns_exact, List.flatMap_def, List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext j
  apply congrArg List.ofFn
  funext i
  exact column_wire M hk t j.val i

theorem wire_zero : wire M 0 = List.replicate k false := by
  rw [nativeBinaryZero_eq_residueBoolWord]
  unfold wire
  rw [← residueZero_decode M, residueEncode_decode]

theorem wire_lowBit (hk : 0 < k) (x : K M) :
    (wire M x).headD false = binaryRead (lambda M hk x) := by
  unfold wire
  rw [constant_readout M hk, residueDecode_encode]

theorem bitMaps_exact (hk : 0 < k) (t : K M) (d : ℕ) :
    bitMaps (((k,residueBoolWord M),wire M t),d) =
      ((List.ofFn fun j : Fin (d+1) => List.ofFn fun i : Fin k =>
        [binaryRead (lambda M hk (residueDecode M (basisVector i) * (0 : K M)^j.val))]).flatten,
        [[true]]) := by
  have hs := congrArg Prod.fst (scalarMaps_exact M hk 0 d)
  change nativeEvalColumns (((k,residueBoolWord M),wire M 0),d) = _ at hs
  unfold bitMaps zeroPower
  simp only [← wire_zero M, hs, List.map_flatten, List.map_ofFn, Function.comp_def, wire_lowBit M hk]

end

end HaltingLCS.NativeCVYComparisonMaps

#print axioms HaltingLCS.NativeCVYComparisonMaps.makePacket_polytime
#print axioms HaltingLCS.NativeCVYComparisonMaps.scalarMaps_exact
#print axioms HaltingLCS.NativeCVYComparisonMaps.bitMaps_exact
