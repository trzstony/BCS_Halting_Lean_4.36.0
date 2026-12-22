import NativeCVYCoefficientExtraction
import NativeKernelPaddedInterpolation
import NativeKernelLinePower

/-! Native finite-field coefficient recovery by weighted sums of scalar
samples. This is shared between the outer affine line and Alice's inner
affine line. The sample array lists the entire field exactly once. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

namespace HaltingLCS.NativeCVYSampledCoefficients

open Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting
open Tuple NativeKernelPaddedInterpolation NativeKernelLinePower
open ProjectionPCPFieldBitNativeCodec ProjectionPCPFieldBitNativeColumns ProjectionPCPFieldBitNativeFieldLabel
open HaltingLCS.NativeConcreteKernel
open scoped BigOperators

abbrev Sample := Word × Word
def encSample : Sample ↪ List Bool := encPair encBits encBits
abbrev Samples := FieldParams × List Sample
def encSamples : Samples ↪ List Bool := encPair encFieldParams (encList encSample)
abbrev Input := Samples × ℕ
def encInput : Input ↪ List Bool := encPair encSamples encUnary

def frame (p : Samples) : NativeKernelPaddedInterpolation.Input := (p.1,0,0,0,[],[])
theorem frame_polytime :
    ComputableInPolyTime frame encSamples NativeKernelPaddedInterpolation.encInput :=
  (fst encFieldParams (encList encSample)).prod (const (0,0,0,[],[]))

def extractExp (p : Input) : ℕ := p.1.2.length - 1 - p.2
theorem extractExp_polytime : ComputableInPolyTime extractExp encInput encUnary := by
  let p := fst encSamples encUnary
  let j := snd encSamples encUnary
  exact unary_sub' (unary_sub' ((length_list encSample).comp p.snd') (const 1)) j

abbrev TermInput := Input × Sample
def encTerm : TermInput ↪ List Bool := encPair encInput encSample

def term (q : TermInput) : Word :=
  nativeBinaryFieldMul (q.1.1.1.2, nativePower ((q.1.1.1,q.2.1),extractExp q.1),q.2.2)

theorem term_polytime : ComputableInPolyTime term encTerm encBits := by
  let p := fst encInput encSample
  let s := snd encInput encSample
  have f := p.fst'.fst'
  have pow := nativePower_polytime.comp ((f.prod s.fst').prod (extractExp_polytime.comp p))
  exact nativeBinaryFieldMul_polytime.comp (f.snd'.prod (pow.prod s.snd'))

def termWords (p : Input) : Words := p.1.2.map (fun q => term (p,q))
theorem termWords_polytime : ComputableInPolyTime termWords encInput encWords :=
  mapWithInput (f := fun p q => term (p,q)) (fst encSamples encUnary).snd' term_polytime

def coeffWord (p : Input) : Word := foldWords false (frame p.1) (termWords p)
theorem coeffWord_polytime : ComputableInPolyTime coeffWord encInput encBits :=
  (foldWords_polytime false).comp ((frame_polytime.comp (fst encSamples encUnary)).prod termWords_polytime)

def coeffIndices (p : Input) := List.range p.2
private theorem coeffIndices_polytime : ComputableInPolyTime coeffIndices encInput (encList encUnary) :=
  unary_range' (snd encSamples encUnary)

def coeffAt (q : Input × ℕ) := coeffWord (q.1.1,q.2)
private theorem coeffAt_polytime : ComputableInPolyTime coeffAt (encPair encInput encUnary) encBits :=
  coeffWord_polytime.comp ((fst encInput encUnary).fst'.prod (snd encInput encUnary))

def allCoeffs (p : Samples × ℕ) : Words := (coeffIndices p).map (fun j => coeffAt (p,j))
theorem allCoeffs_polytime : ComputableInPolyTime allCoeffs (encPair encSamples encUnary) encWords :=
  mapWithInput (list := coeffIndices) (f := fun p j => coeffAt (p,j))
    coeffIndices_polytime coeffAt_polytime

noncomputable section
attribute [local instance] NativeConcreteKernel.nativeFintype NativeConcreteKernel.nativeDecEq
local notation "Bit" => ZMod 2
variable {k : ℕ} (M : Vector Bit (k+1))
variable [Fact (Irreducible (Modulus M))] [Fact (Modulus M).Monic] [Fact ((Modulus M).natDegree = k)]
local notation "Q" => K M
local notation "w" => wire M

theorem power_wire (hk : 0 < k) (a : Q) (j : ℕ) :
    nativePower (((k,residueBoolWord M),w a),j) = w (a^j) := by
  have hm : (Modulus M).Monic := Fact.out
  have hd : (Modulus M).natDegree = k := Fact.out
  have deg : (Modulus M).degree = (k : WithBot ℕ) :=
    (Polynomial.degree_eq_natDegree hm.ne_zero).trans (congrArg (fun n : ℕ => (n : WithBot ℕ)) hd)
  have hLead := hm.coeff_natDegree
  rw [hd,polynomialFromWire_coeff,wireCoeff,dite_eq_left (Nat.lt_succ_self _)] at hLead
  let a₀ := residueEncode M hm hd a
  change nativePower (((k,residueBoolWord M),residueBoolWord a₀),j) = w (a^j)
  rw [nativePower_exact]
  have dec : residueDecode M (residuePower M a₀ j) = a^j := by
    rw [residuePower_decode M a₀ hk hLead hm deg,residueDecode_encode]
  rw [← dec,wire,residueEncode_decode]

def fromActual (p : Polynomial Q) : Samples :=
  ((k,residueBoolWord M), List.ofFn (fun i : Fin (2^k) =>
    let t := (label M).symm i
    (w t,w (p.eval t))))

theorem coeffWord_exact [CharP Q 2] (hk : 0 < k) (p : Polynomial Q) (j : ℕ)
    (hj : j < Fintype.card Q - 1) (hp : p.natDegree < Fintype.card Q - 1) :
    coeffWord (fromActual M p,j) = w (p.coeff j) := by
  let v := fromActual M p
  let e := Fintype.card Q - 1 - j
  let t (i : Fin (2^k)) := (label M).symm i
  have he : extractExp (v,j) = e := by
    simp [extractExp,v,fromActual,e,nativeField_card]
  have hterms : termWords (v,j) = (List.ofFn (fun i : Fin (2^k) => (t i)^e * p.eval (t i))).map w := by
    simp only [termWords,v,fromActual,List.map_ofFn]
    refine congrArg (fun f : Fin (2^k) → Word => List.ofFn f) (funext fun i => ?_)
    change nativeBinaryFieldMul (residueBoolWord M,nativePower (((k,residueBoolWord M),w (t i)),extractExp (v,j)),
      w (p.eval (t i))) = w ((t i)^e * p.eval (t i))
    rw [he,power_wire M hk,wire_mul]
  rw [coeffWord,hterms,foldWords_add_exact M (frame v) rfl,List.sum_ofFn]
  apply congrArg w
  exact ((label M).symm.sum_comp (fun z : Q => z^e * p.eval z)).trans
    (NativeCVYCoefficientExtraction.extract_coeff_charTwo p j hj hp)

theorem allCoeffs_exact [CharP Q 2] (hk : 0 < k) (p : Polynomial Q) (d : ℕ)
    (hd : d ≤ Fintype.card Q - 1) (hp : p.natDegree < Fintype.card Q - 1) :
    allCoeffs (fromActual M p,d) = List.ofFn (fun i : Fin d => w (p.coeff i.val)) := by
  apply List.ext_getElem (by simp [allCoeffs,coeffIndices])
  intro i ha hb
  simp only [allCoeffs,coeffIndices,coeffAt,List.getElem_map,List.getElem_range,List.getElem_ofFn]
  have hi : i < d := by simpa only [List.length_ofFn] using hb
  exact coeffWord_exact M hk p i (hi.trans_le hd) hp

end
end HaltingLCS.NativeCVYSampledCoefficients

#print axioms HaltingLCS.NativeCVYSampledCoefficients.coeffWord_polytime
#print axioms HaltingLCS.NativeCVYSampledCoefficients.coeffWord_exact
