import NativeKernelResources
import NativeConcreteViewLabels
import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeAmbientSupport
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits

/-! Explicit radix names of the native kernel table. This is the actual
point code, with a field-mask digit and a disjoint prefix of input bits. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 380000
namespace HaltingLCS.NativeKernelBitNames

open Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting CVY
open ProjectionPCPFieldBitNativePointCode ProjectionPCPFieldBitNativeChunks
open ProjectionPCPFieldBitNativeCodec ProjectionPCPFieldBitNativeFieldLabel
open HaltingLCS.NativeConcreteKernel HaltingLCS.NativeConcreteViewLabels

abbrev PointInput := (ℕ × ℕ) × ℕ
def encPointInput : PointInput ↪ List Bool := encPair (encPair encUnary encUnary) encNat
def uncode (x : PointInput) : PointWords :=
  chunks (x.1,Cslib.BitString.lowBits (x.1.1*x.1.2) x.2)

theorem uncode_polytime :
    ComputableInPolyTime uncode encPointInput pointWordsEncoding := by
  have h : ComputableInPolyTime (id : PointInput → PointInput) encPointInput encPointInput := id'
  exact chunks_polytime.comp (h.fst'.prod (bitsLow (unary_mul' h.fst'.fst' h.fst'.snd') h.snd'))

abbrev NameInput := (ℕ × ℕ) × (PointWords × List Bool)
def encNameInput : NameInput ↪ List Bool :=
  encPair (encPair encNat encUnary) (encPair pointWordsEncoding encBits)
def proof (x : NameInput) : ℕ :=
  x.1.1 + (ofBits x.2.2 + 2 ^ x.1.2 * nativePointCode x.2.1)

theorem proof_polytime : ComputableInPolyTime proof encNameInput encNat := by
  have h : ComputableInPolyTime (id : NameInput → NameInput) encNameInput encNameInput := id'
  have hm := bitsToNat.comp h.snd'.snd'
  have hp := nativePointCode_polytime.comp h.snd'.fst'
  exact binary_add' h.fst'.fst'
    (binary_add' hm (binary_mul' (binary_two_pow.comp h.fst'.snd') hp))

noncomputable section
attribute [local instance] HaltingLCS.NativeConcreteKernel.nativeFintype
  HaltingLCS.NativeConcreteKernel.nativeDecEq

variable {k d : ℕ} (M : Vector Bit (k+1))
variable [Fact (Irreducible (Modulus M))] [Fact (Modulus M).Monic] [Fact ((Modulus M).natDegree = k)]

def pointWord (z : Fin d → K M) : PointWords := List.ofFn (fun i => wire M (z i))

theorem point_code (z : Fin d → K M) :
    nativePointCode (pointWord M z) = (CanonicalVerifierLines.pointLabel (label M) z).val :=
  nativePointCode_exact (label M) (wire M) (fun _ => by simp [wire,Tuple.residueBoolWord])
    (fieldLabel_exact M Fact.out Fact.out) z

theorem uncode_exact (z : Fin d → K M) :
    uncode ((k,d),nativePointCode (pointWord M z)) = pointWord M z := by
  let bit := fun i : Fin d => wire M (z i)
  have h (i : Fin d) : (bit i).length = k := by simp [bit,wire,Tuple.residueBoolWord]
  have hlen : (pointWord M z).flatten.length = k*d :=
    ProjectionPCPFieldBitNativeAmbientSupport.flatten_len bit h
  change chunks ((k,d),Cslib.BitString.lowBits (k*d) (ofBits (pointWord M z).flatten)) = pointWord M z
  rw [← hlen, ofBits_eq_lsbValue, Cslib.BitString.lowBits_lsbValue]
  exact chunks_flatten_ofFn bit h

theorem proof_exact (n : ℕ) (z : Fin d → K M) (b : K M) :
    proof ((n,k),pointWord M z,wire M b) = (nameEquiv M n d (.inr (z,b))).val := by
  rw [proof_name,proof,point_code]
  simp only [wire, fieldLabel_exact, label]

end
end HaltingLCS.NativeKernelBitNames

#print axioms HaltingLCS.NativeKernelBitNames.uncode_polytime
#print axioms HaltingLCS.NativeKernelBitNames.proof_polytime
#print axioms HaltingLCS.NativeKernelBitNames.proof_exact
#print axioms HaltingLCS.NativeKernelBitNames.uncode_exact
