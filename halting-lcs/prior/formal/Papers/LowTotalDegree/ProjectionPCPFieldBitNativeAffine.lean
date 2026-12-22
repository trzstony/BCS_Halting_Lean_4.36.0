module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativePointCode
public import Papers.LowTotalDegree.TupleNativeBinaryFieldMul
import Mathlib.Tactic

/-! The actual affine line parameter on executable field coefficient
words, including its point-radix label. -/

@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitNativeAffine

open Turing.MultiTapeTM Papers.LowTotalDegree.Tuple
open ProjectionPCPFieldBitNativePointCode
open BCSHalting CanonicalVerifierLines

abbrev PointPair := PointWords × PointWords
abbrev LineData := List Bool × PointPair
abbrev CoordData := (List Bool × List Bool) × (List Bool × List Bool)

def lineDataEncoding : LineData ↪ List Bool :=
  encPair encBits (encPair pointWordsEncoding pointWordsEncoding)

def coordDataEncoding : CoordData ↪ List Bool :=
  encPair (encPair encBits encBits) (encPair encBits encBits)

def affineCoordinate (p : CoordData) : List Bool :=
  nativeResidueAddition (p.2.1, nativeBinaryFieldMul (p.1.1, p.1.2, p.2.2))

theorem affineCoordinate_polytime :
    ComputableInPolyTime affineCoordinate coordDataEncoding encBits := by
  unfold affineCoordinate nativeResidueAddition
  apply ComputableInPolyTime.bitsZipWithInput Bool.xor
  · unfold coordDataEncoding
    fun_prop
  · apply nativeBinaryFieldMul_polytime.comp
    unfold coordDataEncoding nativeMulEncoding
    fun_prop

def affineParameter (p : LineData × List Bool) : PointWords :=
  (p.1.2.1.zip p.1.2.2).map (fun ab => affineCoordinate ((p.1.1, p.2), ab))

theorem affineParameter_polytime :
    ComputableInPolyTime affineParameter (encPair lineDataEncoding encBits)
      pointWordsEncoding := by
  unfold affineParameter pointWordsEncoding
  apply ComputableInPolyTime.mapWithInput
  · apply (ComputableInPolyTime.zip encBits encBits).comp
    unfold lineDataEncoding pointWordsEncoding
    fun_prop
  · apply affineCoordinate_polytime.comp
    unfold lineDataEncoding coordDataEncoding pointWordsEncoding
    fun_prop

def affineParameters (p : LineData × List (List Bool)) : List PointWords :=
  p.2.map (fun t => affineParameter (p.1, t))

theorem affineParameters_polytime :
    ComputableInPolyTime affineParameters (encPair lineDataEncoding (encList encBits))
      (encList pointWordsEncoding) := by
  unfold affineParameters
  apply ComputableInPolyTime.mapWithInput (ComputableInPolyTime.snd _ _)
  apply affineParameter_polytime.comp
  fun_prop

def residueAffine {k : ℕ} (m : Vector (ZMod 2) (k + 1)) (t a b : Vector (ZMod 2) k) :
    Vector (ZMod 2) k :=
  residueAdd a (residueMul m t b)

theorem residueAffine_decode {k : ℕ} (m : Vector (ZMod 2) (k + 1))
    (t a b : Vector (ZMod 2) k) (hLead : m.get (Fin.last k) = 1)
    (hmon : (polynomialFromWire m.get).Monic)
    (hdeg : (polynomialFromWire m.get).degree = k) :
    residueDecode m (residueAffine m t a b) =
      residueDecode m a + residueDecode m t * residueDecode m b := by
  rw [residueAffine, residueAdd_decode, residueMul_decode m _ _ hLead hmon hdeg]

theorem affineCoordinate_exact {k : ℕ} (m : Vector (ZMod 2) (k + 1))
    (t a b : Vector (ZMod 2) k) :
    affineCoordinate ((residueBoolWord m, residueBoolWord t),
      (residueBoolWord a, residueBoolWord b)) =
        residueBoolWord (residueAffine m t a b) := by
  simp only [affineCoordinate, residueAffine, nativeBinaryFieldMul_exact,
    nativeResidueAddition_exact]

theorem affineParameter_exact {k n : ℕ} (m : Vector (ZMod 2) (k + 1))
    (t : Vector (ZMod 2) k) (a b : Fin n → Vector (ZMod 2) k) :
    affineParameter ((residueBoolWord m, List.ofFn (fun i => residueBoolWord (a i)),
      List.ofFn (fun i => residueBoolWord (b i))), residueBoolWord t) =
        List.ofFn (fun i => residueBoolWord (residueAffine m t (a i) (b i))) := by
  apply List.ext_getElem (by simp [affineParameter])
  intro j hj hj'
  simp only [affineParameter, List.getElem_map, List.getElem_zip, List.getElem_ofFn]
  apply affineCoordinate_exact

end Papers.LowTotalDegree.ProjectionPCPFieldBitNativeAffine
