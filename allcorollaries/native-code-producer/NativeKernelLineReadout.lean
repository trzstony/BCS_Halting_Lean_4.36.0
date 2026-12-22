import NativeConcreteKernel
import NativeKernelLinePower

/-! One actual line-view binary readout row: evaluate each polynomial
coefficient basis vector at the given field parameter, multiply by the
actual Hadamard mask, and read the constant residue bit. The matrix
entries are computed, not supplied. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace HaltingLCS.NativeKernelLineReadout

open Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting
open CVY Tuple HaltingLCSKernelSampler
open HaltingLCS.NativeKernelLinePower ProjectionPCPFieldBitNativeColumns
open ProjectionPCPFieldBitNativeCodec
open HaltingLCS.NativeConcreteKernel

abbrev Input := PowerInput × List Bool

def inputEncoding : Input ↪ List Bool := encPair powerEncoding encBits

def readout (p : Input) : List Bool :=
  (nativeEvalColumns p.1).map (fun w =>
    (nativeBinaryFieldMul (p.1.1.1.2, p.2, w)).headD false)

theorem readout_polytime : ComputableInPolyTime readout inputEncoding encBits := by
  have hi := fst powerEncoding encBits
  have hl : ComputableInPolyTime (fun p : Input => nativeEvalColumns p.1)
      inputEncoding (encList encBits) := nativeEvalColumns_polytime.comp hi
  let outer := fst inputEncoding encBits
  have hm := outer.fst'.fst'.fst'.snd'
  have hb := outer.snd'
  have hw := snd inputEncoding encBits
  exact mapToBitsWithInput hl ((headD (encA := encBool) (encL := encBits) false).comp
    (nativeBinaryFieldMul_polytime.comp (hm.prod (hb.prod hw))))

variable {k : ℕ} (M : Vector Bit (k+1))
variable [Fact (Irreducible (Modulus M))] [Fact (Modulus M).Monic] [Fact ((Modulus M).natDegree = k)]

theorem constant_readout (hk : 0 < k) (v : Vector Bit k) :
    (residueBoolWord v).headD false = binaryRead (lambda M hk (residueDecode M v)) := by
  change (residueBoolWord v).headD false =
    decide (coefficientBasis M (Fact.out) (Fact.out) (residueDecode M v) ⟨0,hk⟩ = 1)
  rw [coefficientBasis_decode]
  unfold residueBoolWord
  cases k with
  | zero => omega
  | succ k =>
    rw [List.ofFn_succ]
    rfl

/-- Exact degree-then-residue-coefficient row order over the original
field functional. Here `t` is the canonical affine parameter and
`b` is the sampled field mask; neither is a supplied linear map. -/
theorem readout_exact (hk : 0 < k)
    (t b : Vector Bit k) (d : ℕ) :
    readout ((((k, residueBoolWord M), residueBoolWord t), d), residueBoolWord b) =
      (List.ofFn fun j : Fin (d+1) => List.ofFn fun i : Fin k =>
        binaryRead (fieldEncode (lambda M hk) (residueDecode M b)
          (residueDecode M (basisVector i) * (residueDecode M t) ^ j.val))).flatten := by
  have hm : (Modulus M).Monic := Fact.out
  have hLead := hm.coeff_natDegree
  rw [(Fact.out : (Modulus M).natDegree = k), polynomialFromWire_coeff, wireCoeff,
    dite_eq_left (Nat.lt_succ_self _)] at hLead
  have hd : (Modulus M).degree = k := (Polynomial.degree_eq_natDegree hm.ne_zero).trans
    (congrArg (fun z : ℕ => (z : WithBot ℕ)) (Fact.out : (Modulus M).natDegree = k))
  unfold readout
  simp only [nativeEvalColumns_exact, List.flatMap_def, List.map_flatten, List.map_ofFn,
    Function.comp_def]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext j
  apply congrArg List.ofFn
  funext i
  rw [nativeBinaryFieldMul_exact, constant_readout M hk, residueMul_decode M _ _ hLead hm hd,
    residueMul_decode M _ _ hLead hm hd, residuePower_decode M t hk hLead hm hd]
  rfl

end HaltingLCS.NativeKernelLineReadout

#print axioms HaltingLCS.NativeKernelLineReadout.readout_polytime
#print axioms HaltingLCS.NativeKernelLineReadout.readout_exact
