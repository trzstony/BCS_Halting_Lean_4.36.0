module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeLineCandidateExact
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import Mathlib.Tactic

/-! Evaluate exactly the canonical parameterization of a previously
encoded affine line, using only its two numeric point labels. -/

@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitNativeLinePoint

open Turing.MultiTapeTM Papers.LowTotalDegree.Tuple Polynomial
open BCSHalting LocalVerifierSampler CanonicalVerifierLines
open ProjectionPCPFieldBitChosenField ProjectionPCPFieldBitNativeLayout
open ProjectionPCPFieldBitNativePointCode ProjectionPCPFieldBitNativeChunks
open ProjectionPCPFieldBitNativeAmbient ProjectionPCPFieldBitNativeAmbientSupport
open ProjectionPCPFieldBitNativeCodec ProjectionPCPFieldBitNativeFieldLabel
open ProjectionPCPFieldBitNativeAffine ProjectionPCPFieldBitNativeLineExact
open ProjectionPCPFieldBitNativeLineCandidates ProjectionPCPFieldBitNativeLineCandidateExact

def packedPoint (p : (ℕ × Bool) × ℕ) : PointWords :=
  chunks ((fieldBits p.1.1, ambientDim p.1), Cslib.BitString.lowBits (ambientWidth p.1) p.2)

def packedPointEncoding : ((ℕ × Bool) × ℕ) ↪ List Bool :=
  encPair (encPair encUnary encBool) encNat

theorem packedPoint_polytime :
    ComputableInPolyTime packedPoint packedPointEncoding pointWordsEncoding := by
  have hp := ComputableInPolyTime.fst (encPair encUnary encBool) encNat
  have hk := (fieldBits_polytime.comp (ComputableInPolyTime.fst encUnary encBool)).comp hp
  have hd := ambientDim_polytime.comp hp
  have hw := ambientWidth_polytime.comp hp
  have hc := ComputableInPolyTime.bitsLow hw (ComputableInPolyTime.snd _ _)
  exact chunks_polytime.comp ((hk.prod hd).prod hc)

abbrev LineInput := (ℕ × Bool) × (List Bool × NumPair)

def lineInputEncoding : LineInput ↪ List Bool :=
  encPair (encPair encUnary encBool) (encPair encBits numPairEncoding)

def inflateLine (p : LineInput) : LineData :=
  let a := packedPoint (p.1, p.2.2.1)
  let b := packedPoint (p.1, p.2.2.2)
  (p.2.1, a, pairDifference (b, a))

theorem inflateLine_polytime :
    ComputableInPolyTime inflateLine lineInputEncoding lineDataEncoding := by
  have ha : ComputableInPolyTime (fun p : LineInput => packedPoint (p.1, p.2.2.1))
      lineInputEncoding pointWordsEncoding := by
    apply packedPoint_polytime.comp
    unfold lineInputEncoding packedPointEncoding numPairEncoding
    fun_prop
  have hb : ComputableInPolyTime (fun p : LineInput => packedPoint (p.1, p.2.2.2))
      lineInputEncoding pointWordsEncoding := by
    apply packedPoint_polytime.comp
    unfold lineInputEncoding packedPointEncoding numPairEncoding
    fun_prop
  have hm : ComputableInPolyTime (fun p : LineInput => p.2.1) lineInputEncoding encBits := by
    unfold lineInputEncoding
    fun_prop
  exact hm.prod (ha.prod (pairDifference_polytime.comp (hb.prod ha)))

def nativeLinePoint (p : LineInput × List Bool) : PointWords :=
  affineParameter (inflateLine p.1, p.2)

theorem nativeLinePoint_polytime :
    ComputableInPolyTime nativeLinePoint (encPair lineInputEncoding encBits)
      pointWordsEncoding :=
  affineParameter_polytime.comp ((inflateLine_polytime.comp (ComputableInPolyTime.fst _ _)).prod
    (ComputableInPolyTime.snd _ _))

theorem packedPoint_exact {n : ℕ} (b : Bool) (m : Vector (ZMod 2) (fieldBits n + 1))
    (hm : (Modulus m).Monic) (hd : (Modulus m).natDegree = fieldBits n)
    (a : Fin (ambientDim (n, b)) → AdjoinRoot (Modulus m)) :
    packedPoint ((n, b), (pointLabel (fieldLabel m hm hd) a).val) = encodePoint m hm hd a := by
  have he : nativePointCode (encodePoint m hm hd a) = (pointLabel (fieldLabel m hm hd) a).val :=
    nativePointCode_exact (fieldLabel m hm hd)
      (fun x => residueBoolWord (residueEncode m hm hd x)) (fun _ => by simp [residueBoolWord])
      (fieldLabel_exact m hm hd) _
  have hlen : (encodePoint m hm hd a).flatten.length = ambientWidth (n, b) :=
    flatten_len _ (fun _ => by simp [residueBoolWord])
  have hL : Cslib.BitString.lowBits (ambientWidth (n, b))
      (nativePointCode (encodePoint m hm hd a)) = (encodePoint m hm hd a).flatten := by
    apply Cslib.BitString.lsbValue_injective (by simp [hlen])
    rw [Cslib.BitString.lsbValue_lowBits]
    · exact (Cslib.BitString.lsbValue_eq_foldr_bit _).symm
    · have ht := Cslib.BitString.lsbValue_lt (encodePoint m hm hd a).flatten
      rw [Cslib.BitString.lsbValue_eq_foldr_bit, hlen] at ht
      exact ht
  unfold packedPoint
  rw [← he, hL]
  exact chunks_flatten_ofFn _ (fun _ => by simp [residueBoolWord])

variable {n : ℕ} (flag : Bool) (m : Vector (ZMod 2) (fieldBits n + 1))
variable [Fact (Irreducible (Modulus m))] [Fintype (AdjoinRoot (Modulus m))]
variable [DecidableEq (AdjoinRoot (Modulus m))]
variable (hm : (Modulus m).Monic) (hd : (Modulus m).natDegree = fieldBits n)

theorem inflateLine_exact (l : Line (AdjoinRoot (Modulus m)) (ambientDim (n, flag))) :
    inflateLine ((n, flag), residueBoolWord m, canonicalPair m hm hd l) =
      linePacket m hm hd (CanonicalVerifierLines.base (fieldLabel m hm hd) l)
        (CanonicalVerifierLines.step (fieldLabel m hm hd) l) := by
  have ha := packedPoint_exact flag m hm hd ((pointLabel (fieldLabel m hm hd)).symm
    (first (fieldLabel m hm hd) l))
  have hb := packedPoint_exact flag m hm hd ((pointLabel (fieldLabel m hm hd)).symm
    (second (fieldLabel m hm hd) l))
  simp only [Equiv.apply_symm_apply] at ha hb
  rw [inflateLine, canonicalPair]
  dsimp only
  rw [ha, hb, pointDifference_exact]
  rfl

theorem nativeLinePoint_exact (hLead : m.get (Fin.last (fieldBits n)) = 1)
    (l : Line (AdjoinRoot (Modulus m)) (ambientDim (n, flag))) (t : Vector (ZMod 2) (fieldBits n)) :
    nativeLinePoint (((n, flag), residueBoolWord m, canonicalPair m hm hd l), residueBoolWord t) =
      encodePoint m hm hd
        (CanonicalVerifierLines.point (fieldLabel m hm hd) l (residueDecode m t)) := by
  have hdeg : (Modulus m).degree = (fieldBits n : WithBot ℕ) := by
    rw [degree_eq_natDegree hm.ne_zero, hd]
  unfold nativeLinePoint
  rw [inflateLine_exact]
  simp only [linePacket, encodePoint, affineParameter_exact, CanonicalVerifierLines.point]
  apply congrArg List.ofFn
  funext i
  apply congrArg residueBoolWord
  apply (Function.LeftInverse.injective (residueEncode_decode m hm hd))
  rw [residueAffine_decode m _ _ _ hLead hm hdeg, residueDecode_encode, residueDecode_encode,
    residueDecode_encode]
  rfl

end Papers.LowTotalDegree.ProjectionPCPFieldBitNativeLinePoint
