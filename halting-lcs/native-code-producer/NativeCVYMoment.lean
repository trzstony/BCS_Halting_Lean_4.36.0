import NativeCVYProbeTransport
import NativeKernelLinePower
import NativeConcreteKernel
import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeAffine

/-! Native Frobenius probes computed by repeated squaring. The iteration
count is the dimension, not a unary encoding of the exponent 2^i. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option linter.unusedSectionVars false

namespace HaltingLCS.NativeCVYMoment

open Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting
open ProjectionPCPFieldBitNativeCodec ProjectionPCPFieldBitNativeFieldLabel
open ProjectionPCPFieldBitNativeColumns (FieldP fieldPEncoding)
open ProjectionPCPFieldBitNativeAffine ProjectionPCPFieldBitNativePointCode
open HaltingLCS.NativeKernelLinePower HaltingLCS.NativeConcreteKernel
open CVY Tuple

def squareStep (p : FieldP) (u : List Bool) (_ : Bool) : List Bool :=
  (nativeBinaryFieldMul (p.2,u,u)).take p.1

def squarePower (p : PowerInput) : List Bool :=
  (List.replicate p.2 true).foldl (squareStep p.1.1) (p.1.2.take p.1.1.1)

private theorem square_length (p : FieldP) (l : List Bool) (acc : List Bool)
    (h : acc.length ≤ p.1) : (l.foldl (squareStep p) acc).length ≤ p.1 := by
  induction l generalizing acc with
  | nil => exact h
  | cons x xs ih =>
    apply ih
    simp [squareStep]

theorem squarePower_polytime : ComputableInPolyTime squarePower powerEncoding encBits := by
  let ep := encPair fieldPEncoding encBits
  have h := fst ep encUnary
  have hk := h.fst'.fst'
  have hs := h.snd'
  have hr : ComputableInPolyTime (fun p : PowerInput => List.replicate p.2 true)
      powerEncoding (encList encBool) := bitsToList.comp ((bitsReplicate true).comp (snd ep encUnary))
  let outer := fst (encPair fieldPEncoding encBits) encBool
  let prm := outer.fst'
  let acc := outer.snd'
  have hstep : ComputableInPolyTime (fun p : (FieldP × List Bool) × Bool =>
      squareStep p.1.1 p.1.2 p.2) (encPair (encPair fieldPEncoding encBits) encBool) encBits := by
    exact bitsTakeWithInput (nativeBinaryFieldMul_polytime.comp
      (prm.snd'.prod (acc.prod acc))) prm.fst'
  have hb : PolyBounded (fun p : PowerInput => ((encPair ep encUnary) p).length) (fun p => p.1.1.1) := by
    simpa only [encUnary_apply, List.length_replicate] using hk.polyBounded_length
  exact foldlWith (step := squareStep) h.fst' hr (bitsTakeWithInput hs hk) hstep hb
    (fun p i _ => by
      simp only [encBits_apply]
      apply square_length
      simp)

def residueSquare {k : ℕ} (m : Vector Bit (k+1)) (v : Vector Bit k) : ℕ → Vector Bit k
  | 0 => v
  | j+1 => residueMul m (residueSquare m v j) (residueSquare m v j)

theorem squarePower_exact {k : ℕ} (m : Vector Bit (k+1)) (v : Vector Bit k) (j : ℕ) :
    squarePower (((k,residueBoolWord m),residueBoolWord v),j) =
      residueBoolWord (residueSquare m v j) := by
  induction j with
  | zero =>
    change (residueBoolWord v).take k = residueBoolWord v
    rw [List.take_of_length_le (by simp [residueBoolWord])]
  | succ j ih =>
    change (List.replicate (j+1) true).foldl (squareStep (k,residueBoolWord m))
      ((residueBoolWord v).take k) = _
    rw [List.replicate_succ', List.foldl_append]
    change squareStep (k,residueBoolWord m)
      (squarePower (((k,residueBoolWord m),residueBoolWord v),j)) true = _
    rw [ih]
    simp only [squareStep, nativeBinaryFieldMul_exact]
    rw [List.take_of_length_le (by simp [residueBoolWord]), residueSquare]

theorem residueSquare_decode {k : ℕ} (m : Vector Bit (k+1)) (v : Vector Bit k)
    (hLead : m.get (Fin.last k) = 1) (hm : (Modulus m).Monic)
    (hd : (Modulus m).degree = k) (j : ℕ) :
    residueDecode m (residueSquare m v j) = (residueDecode m v)^(2^j) := by
  induction j with
  | zero => simp [residueSquare]
  | succ j ih => rw [residueSquare, residueMul_decode m _ _ hLead hm hd, ih, pow_succ, pow_mul, pow_two]

def nativeMoment (p : PowerInput) : PointWords :=
  (List.range p.2).map (fun j => squarePower (p.1,j))

theorem nativeMoment_polytime : ComputableInPolyTime nativeMoment powerEncoding pointWordsEncoding := by
  let ep := encPair fieldPEncoding encBits
  have hp := fst ep encUnary
  have hj := snd ep encUnary
  have ha := fst powerEncoding encUnary
  have hb := snd powerEncoding encUnary
  exact mapWithInput (unary_range' hj)
    (squarePower_polytime.comp ((hp.comp ha).prod hb))

theorem nativeMoment_exact {k : ℕ} (M : Vector Bit (k+1))
    [Fact (Irreducible (Modulus M))] [Fact (Modulus M).Monic] [Fact ((Modulus M).natDegree = k)]
    (t : K M) (s : ℕ) :
    nativeMoment (((k,residueBoolWord M),wire M t),s) =
      List.ofFn (wire M ∘ CVY.momentPoint s t) := by
  let hm : (Modulus M).Monic := Fact.out
  let hdn : (Modulus M).natDegree = k := Fact.out
  have hLead := hm.coeff_natDegree
  rw [hdn, polynomialFromWire_coeff, wireCoeff, dite_eq_left (Nat.lt_succ_self _)] at hLead
  have hd : (Modulus M).degree = k := (Polynomial.degree_eq_natDegree hm.ne_zero).trans
    (congrArg (fun x : ℕ => (x : WithBot ℕ)) hdn)
  apply List.ext_getElem (by simp [nativeMoment])
  intro j hj hj'
  simp only [nativeMoment, List.getElem_map, List.getElem_range, List.getElem_ofFn, Function.comp_apply]
  change squarePower (((k,residueBoolWord M),residueBoolWord (residueEncode M hm hdn t)),j) =
    wire M (t^(2^j))
  rw [squarePower_exact]
  let z := residueSquare M (residueEncode M hm hdn t) j
  have hz : residueDecode M z = t^(2^j) := by
    dsimp only [z]
    rw [residueSquare_decode M _ hLead hm hd, residueDecode_encode]
  change residueBoolWord z = _
  calc
    _ = wire M (residueDecode M z) := congrArg residueBoolWord (residueEncode_decode M hm hdn z).symm
    _ = _ := congrArg (wire M) hz

end HaltingLCS.NativeCVYMoment

#print axioms HaltingLCS.NativeCVYMoment.nativeMoment_polytime
#print axioms HaltingLCS.NativeCVYMoment.nativeMoment_exact
