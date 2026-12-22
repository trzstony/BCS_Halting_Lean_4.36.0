module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeLineExact
public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeAmbientSupport
import Mathlib.Tactic

/-! Enumerate the canonical keys of all lines by considering all actual
ordered distinct ambient points. This candidate list can contain repeated
line keys before the native support deduplication. -/

@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitNativeLineCandidates

open Turing.MultiTapeTM Papers.LowTotalDegree.Tuple
open ProjectionPCPFieldBitNativePointCode ProjectionPCPFieldBitNativeAmbient
open ProjectionPCPFieldBitNativeAffine ProjectionPCPFieldBitNativeLineExact

abbrev NumPair := ℕ × ℕ
abbrev Input := (ℕ × Bool) × List Bool

def numPairEncoding : NumPair ↪ List Bool := encPair encNat encNat

def inputEncoding : Input ↪ List Bool := encPair (encPair encUnary encBool) encBits

def pairDifference (p : PointWords × PointWords) : PointWords :=
  (p.1.zip p.2).map nativeResidueAddition

theorem pairDifference_polytime :
    ComputableInPolyTime pairDifference (encPair pointWordsEncoding pointWordsEncoding)
      pointWordsEncoding := by
  unfold pairDifference pointWordsEncoding
  exact (ComputableInPolyTime.map (ComputableInPolyTime.bitsZipWith Bool.xor)).comp
    (ComputableInPolyTime.zip encBits encBits)

def candidateData (p : (Input × PointWords) × PointWords) : ℕ × LineData :=
  (p.1.1.1.1, p.1.1.2, p.1.2, pairDifference (p.2, p.1.2))

def candidateLine : ((Input × PointWords) × PointWords) → Option NumPair :=
  chosenLineCode ∘ candidateData

def candidate (p : (Input × PointWords) × PointWords) : Option NumPair :=
  if p.1.2 == p.2 then none else candidateLine p

def candidateEncoding : ((Input × PointWords) × PointWords) ↪ List Bool :=
  encPair (encPair inputEncoding pointWordsEncoding) pointWordsEncoding

theorem candidateData_polytime :
    ComputableInPolyTime candidateData candidateEncoding (encPair encUnary lineDataEncoding) := by
  have ha : ComputableInPolyTime (fun p : (Input × PointWords) × PointWords => p.1.2)
      candidateEncoding pointWordsEncoding := by
    unfold candidateEncoding
    fun_prop
  have hb : ComputableInPolyTime (fun p : (Input × PointWords) × PointWords => p.2)
      candidateEncoding pointWordsEncoding := ComputableInPolyTime.snd _ _
  have hn : ComputableInPolyTime (fun p : (Input × PointWords) × PointWords => p.1.1.1.1)
      candidateEncoding encUnary := by
    unfold candidateEncoding inputEncoding
    fun_prop
  have hm : ComputableInPolyTime (fun p : (Input × PointWords) × PointWords => p.1.1.2)
      candidateEncoding encBits := by
    unfold candidateEncoding inputEncoding
    fun_prop
  have hd := pairDifference_polytime.comp (hb.prod ha)
  exact hn.prod (hm.prod (ha.prod hd))

theorem candidateLine_polytime :
    ComputableInPolyTime candidateLine candidateEncoding (encOption numPairEncoding) :=
  ComputableInPolyTime.comp (f := chosenLineCode) (g := candidateData)
    chosenLineCode_polytime candidateData_polytime

theorem candidate_polytime :
    ComputableInPolyTime candidate candidateEncoding (encOption numPairEncoding) := by
  have ha : ComputableInPolyTime (fun p : (Input × PointWords) × PointWords => p.1.2)
      candidateEncoding pointWordsEncoding := by
    unfold candidateEncoding
    fun_prop
  have hb : ComputableInPolyTime (fun p : (Input × PointWords) × PointWords => p.2)
      candidateEncoding pointWordsEncoding := ComputableInPolyTime.snd _ _
  exact (ha.beq hb).ite (.const none) candidateLine_polytime

def oneCandidate : ((Input × PointWords) × PointWords) → List NumPair :=
  Option.toList ∘ candidate

private theorem optionToList_polytime {A : Type} (e : A ↪ List Bool) :
    ComputableInPolyTime Option.toList (encOption e) (encList e) := by
  have hs : ComputableInPolyTime (fun p : Option A × A => p.2) (encPair (encOption e) e) e :=
    ComputableInPolyTime.snd _ _
  have hn : ComputableInPolyTime (fun _ : Option A × A => ([] : List A))
      (encPair (encOption e) e) (encList e) := .const []
  have h : ComputableInPolyTime (fun p : Option A × A => [p.2])
      (encPair (encOption e) e) (encList e) := (ComputableInPolyTime.cons e).comp (hs.prod hn)
  have hC : ComputableInPolyTime (fun q : Option A => q.elim [] (fun c => [c]))
      (encOption e) (encList e) :=
    ComputableInPolyTime.optionElimWithInput (value := id) (body := fun _ c => [c])
      .id' (.const []) h
  exact hC.of_enc_eq (fun p => by cases p <;> rfl)

theorem oneCandidate_polytime :
    ComputableInPolyTime oneCandidate candidateEncoding (encList numPairEncoding) :=
  ComputableInPolyTime.comp (f := Option.toList) (g := candidate)
    (optionToList_polytime numPairEncoding) candidate_polytime

def candidatesAt (p : Input × PointWords) : List NumPair :=
  (ambientPoints p.1.1).flatMap (fun b => oneCandidate (p, b))

theorem candidatesAt_polytime :
    ComputableInPolyTime candidatesAt (encPair inputEncoding pointWordsEncoding)
      (encList numPairEncoding) := by
  have hp : ComputableInPolyTime (fun p : Input × PointWords => p.1.1)
      (encPair inputEncoding pointWordsEncoding) (encPair encUnary encBool) := by
    unfold inputEncoding
    fun_prop
  exact ComputableInPolyTime.flatMapWithInput (ambientPoints_polytime.comp hp) oneCandidate_polytime

def candidates (p : Input) : List NumPair :=
  (ambientPoints p.1).flatMap (fun a => candidatesAt (p, a))

theorem candidates_polytime :
    ComputableInPolyTime candidates inputEncoding (encList numPairEncoding) :=
  ComputableInPolyTime.flatMapWithInput
    (ambientPoints_polytime.comp (ComputableInPolyTime.fst _ _)) candidatesAt_polytime

end Papers.LowTotalDegree.ProjectionPCPFieldBitNativeLineCandidates
