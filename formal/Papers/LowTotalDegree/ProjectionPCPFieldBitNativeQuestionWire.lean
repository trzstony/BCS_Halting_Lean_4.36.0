module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeDrawSupport
public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeLinePoint
public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeCurvePreparation
public import Papers.LowTotalDegree.ProjectionPCPCompactNativeClausePackets
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import Mathlib.Tactic

/-! Emit the actual two native visible field names, with the hidden
check2/check3 label omitted from their common Alice curve question. -/

@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitNativeQuestionWire

open Turing.MultiTapeTM ProjectionPCPFieldBitNativeNameCodec
open ProjectionPCPFieldBitNativeDrawSupport ProjectionPCPFieldBitNativeLinePoint
open ProjectionPCPFieldBitNativePointCode ProjectionPCPFieldBitNativeCurvePreparation
open ProjectionPCPCompactNativeClausePackets

abbrev QuerySetup := Common × List Targets
abbrev QueryInput := QuerySetup × DrawWire

def querySetupEncoding : QuerySetup ↪ List Bool :=
  encPair commonEncoding (encList (encList targetEncoding))

def queryInputEncoding : QueryInput ↪ List Bool :=
  encPair querySetupEncoding drawWireEncoding

def namePairEncoding : (NameWire × NameWire) ↪ List Bool :=
  encPair nameWireEncoding nameWireEncoding

def setupLayout (p : QuerySetup) : ℕ := p.1.1.1

def setupModulus (p : QuerySetup) : List Bool := p.1.1.2.2

theorem setupLayout_polytime : ComputableInPolyTime setupLayout querySetupEncoding encUnary := by
  unfold setupLayout querySetupEncoding commonEncoding
  fun_prop

theorem setupModulus_polytime : ComputableInPolyTime setupModulus querySetupEncoding encBits := by
  unfold setupModulus querySetupEncoding commonEncoding
    ProjectionPCPFieldBitNativeColumns.fieldPEncoding
  fun_prop

def packedTargets (p : QuerySetup × ℕ) : List PointWire :=
  (p.1.2.getD p.2 []).map Prod.fst

theorem packedTargets_polytime :
    ComputableInPolyTime packedTargets (encPair querySetupEncoding encNat)
      (encList pointWireEncoding) := by
  have h :
      ComputableInPolyTime (fun p : QuerySetup × ℕ => p.1.2.getD p.2 [])
        (encPair querySetupEncoding encNat) (encList targetEncoding) := by
    apply ComputableInPolyTime.listGetD_binary
      (encA := encList targetEncoding) (encL := encList (encList targetEncoding)) []
    · unfold querySetupEncoding
      fun_prop
    · exact ComputableInPolyTime.snd _ _
  exact (ComputableInPolyTime.map (ComputableInPolyTime.fst pointWireEncoding encBool)).comp h

def innerLinePoint (p : QuerySetup × LineArgs) : PointWire :=
  nativeLinePoint (((setupLayout p.1, true), setupModulus p.1, p.2.1), p.2.2)

theorem innerLinePoint_polytime :
    ComputableInPolyTime innerLinePoint (encPair querySetupEncoding lineArgsEncoding)
      pointWireEncoding := by
  apply nativeLinePoint_polytime.comp
  unfold lineInputEncoding lineArgsEncoding
  let hsetup := ComputableInPolyTime.fst querySetupEncoding lineArgsEncoding
  have hn := setupLayout_polytime.comp hsetup
  have hm := setupModulus_polytime.comp hsetup
  fun_prop

def outerLinePoint (p : QuerySetup × LineArgs) : PointWire :=
  nativeLinePoint (((setupLayout p.1, false), setupModulus p.1, p.2.1), p.2.2)

theorem outerLinePoint_polytime :
    ComputableInPolyTime outerLinePoint (encPair querySetupEncoding lineArgsEncoding)
      pointWireEncoding := by
  apply nativeLinePoint_polytime.comp
  unfold lineInputEncoding lineArgsEncoding
  let hsetup := ComputableInPolyTime.fst querySetupEncoding lineArgsEncoding
  have hn := setupLayout_polytime.comp hsetup
  have hm := setupModulus_polytime.comp hsetup
  fun_prop

def actualInnerPoint (p : QuerySetup × (JobWire × InnerArgs)) : PointWire :=
  nativeInnerCurvePoint (p.1.1, !p.2.1.isLeft, p.2.2.1.1, p.2.2.1.2, p.2.2.2)

def innerPayloadEncoding : (JobWire × InnerArgs) ↪ List Bool :=
  encPair jobWireEncoding innerArgsEncoding

theorem actualInnerPoint_polytime :
    ComputableInPolyTime actualInnerPoint (encPair querySetupEncoding innerPayloadEncoding)
      pointWireEncoding := by
  have hJ : ComputableInPolyTime (fun p : QuerySetup × (JobWire × InnerArgs) => p.2.1)
      (encPair querySetupEncoding innerPayloadEncoding) jobWireEncoding := by
    unfold innerPayloadEncoding
    fun_prop
  have hS := ComputableInPolyTime.sumGetRight? hJ
  have hcert := (ComputableInDegree.isSome (encPair encNat pointWireEncoding)).computableInPolyTime
  have hB := hcert.comp hS
  have hb : ComputableInPolyTime (fun p : QuerySetup × (JobWire × InnerArgs) => !p.2.1.isLeft)
      (encPair querySetupEncoding innerPayloadEncoding) encBool :=
    hB.of_enc_eq (fun p => by obtain ⟨x, j, args⟩ := p; cases j <;> rfl)
  apply nativeInnerCurvePoint_polytime.comp
  unfold innerInputEncoding innerPayloadEncoding innerArgsEncoding curveArgsEncoding
    querySetupEncoding at *
  fun_prop

def outerClausePoint (p : QuerySetup × (ℕ × (PointWire × Word))) : PointWire :=
  nativeOuterCurvePoint (p.1.1, packedTargets (p.1, p.2.1), p.2.2.1, p.2.2.2)

def outerClauseInputEncoding : (QuerySetup × (ℕ × (PointWire × Word))) ↪ List Bool :=
  encPair querySetupEncoding (encPair encNat (encPair pointWireEncoding encBits))

theorem outerClausePoint_polytime :
    ComputableInPolyTime outerClausePoint outerClauseInputEncoding pointWireEncoding := by
  have hT : ComputableInPolyTime (fun p : QuerySetup × (ℕ × (PointWire × Word)) =>
      (p.1, p.2.1)) outerClauseInputEncoding (encPair querySetupEncoding encNat) := by
    unfold outerClauseInputEncoding
    fun_prop
  have h := packedTargets_polytime.comp hT
  apply nativeOuterCurvePoint_polytime.comp
  unfold outerInputEncoding outerClauseInputEncoding querySetupEncoding at *
  fun_prop

def lineQuestions (p : QuerySetup × (JobWire × LineArgs)) : NameWire × NameWire :=
  (.inl (.inl (p.2.1, p.2.2.1)), .inr (.inl (p.2.1, innerLinePoint (p.1, p.2.2))))

def innerQuestions (p : QuerySetup × (JobWire × InnerArgs)) : NameWire × NameWire :=
  (.inl (.inr (p.2.1, p.2.2.1)), .inr (.inl (p.2.1, actualInnerPoint p)))

abbrev OuterPayload := JobWire × CurveArgs

def outerLineData (p : (QuerySetup × OuterPayload) × LineWire) : QuerySetup × LineArgs :=
  (p.1.1, p.2, p.1.2.2.1)

def outerClauseData (p : (QuerySetup × OuterPayload) × (ℕ × PointWire)) :
    QuerySetup × (ℕ × (PointWire × Word)) :=
  (p.1.1, p.2.1, p.2.2, p.1.2.2.1)

def outerPoint (p : QuerySetup × OuterPayload) : PointWire :=
  p.2.1.elim (fun l => outerLinePoint (outerLineData (p, l)))
    (fun j => outerClausePoint (outerClauseData (p, j)))

def outerQuestions (p : QuerySetup × (JobWire × CurveArgs)) : NameWire × NameWire :=
  (.inl (.inr (p.2.1, p.2.2)), .inr (.inr (outerPoint p)))

def outerPayloadEncoding : (JobWire × CurveArgs) ↪ List Bool :=
  encPair jobWireEncoding curveArgsEncoding

theorem lineQuestions_polytime :
    ComputableInPolyTime lineQuestions
      (encPair querySetupEncoding (encPair jobWireEncoding lineArgsEncoding)) namePairEncoding := by
  have hp : ComputableInPolyTime (fun p : QuerySetup × (JobWire × LineArgs) => (p.1, p.2.2))
      (encPair querySetupEncoding (encPair jobWireEncoding lineArgsEncoding))
      (encPair querySetupEncoding lineArgsEncoding) := by fun_prop
  have h := innerLinePoint_polytime.comp hp
  unfold lineQuestions namePairEncoding nameWireEncoding aWireEncoding bWireEncoding
    lineArgsEncoding
  fun_prop

theorem innerQuestions_polytime :
    ComputableInPolyTime innerQuestions (encPair querySetupEncoding innerPayloadEncoding)
      namePairEncoding := by
  have h := actualInnerPoint_polytime
  unfold innerQuestions namePairEncoding nameWireEncoding aWireEncoding bWireEncoding
    innerPayloadEncoding innerArgsEncoding at *
  fun_prop

private theorem outerLineData_polytime :
    ComputableInPolyTime outerLineData
      (encPair (encPair querySetupEncoding outerPayloadEncoding) lineWireEncoding)
      (encPair querySetupEncoding lineArgsEncoding) := by
  unfold outerLineData outerPayloadEncoding curveArgsEncoding lineArgsEncoding
  fun_prop

private theorem outerClauseData_polytime :
    ComputableInPolyTime outerClauseData
      (encPair (encPair querySetupEncoding outerPayloadEncoding) (encPair encNat pointWireEncoding))
      outerClauseInputEncoding := by
  unfold outerClauseData outerPayloadEncoding outerClauseInputEncoding curveArgsEncoding
  fun_prop

private def lineAt : (QuerySetup × OuterPayload) × LineWire → PointWire :=
  outerLinePoint ∘ outerLineData

private def clauseAt : (QuerySetup × OuterPayload) × (ℕ × PointWire) → PointWire :=
  outerClausePoint ∘ outerClauseData

private theorem lineAt_polytime :
    ComputableInPolyTime lineAt
      (encPair (encPair querySetupEncoding outerPayloadEncoding) lineWireEncoding)
      pointWireEncoding :=
  ComputableInPolyTime.comp (f := outerLinePoint) (g := outerLineData)
    outerLinePoint_polytime outerLineData_polytime

private theorem clauseAt_polytime :
    ComputableInPolyTime clauseAt
      (encPair (encPair querySetupEncoding outerPayloadEncoding) (encPair encNat pointWireEncoding))
      pointWireEncoding :=
  ComputableInPolyTime.comp (f := outerClausePoint) (g := outerClauseData)
    outerClausePoint_polytime outerClauseData_polytime

theorem outerPoint_polytime :
    ComputableInPolyTime outerPoint (encPair querySetupEncoding outerPayloadEncoding)
      pointWireEncoding := by
  have hJ : ComputableInPolyTime (fun p : QuerySetup × OuterPayload => p.2.1)
      (encPair querySetupEncoding outerPayloadEncoding) jobWireEncoding := by
    unfold outerPayloadEncoding
    fun_prop
  exact ComputableInPolyTime.sumElimWithInput (value := fun p => p.2.1)
    (left := fun p l => lineAt (p, l)) (right := fun p j => clauseAt (p, j))
    hJ lineAt_polytime clauseAt_polytime

theorem outerQuestions_polytime :
    ComputableInPolyTime outerQuestions (encPair querySetupEncoding outerPayloadEncoding)
      namePairEncoding := by
  have h := outerPoint_polytime
  unfold outerQuestions namePairEncoding nameWireEncoding aWireEncoding bWireEncoding
    outerPayloadEncoding at *
  fun_prop

def nativeQuestions (p : QueryInput) : NameWire × NameWire :=
  p.2.elim (fun d => lineQuestions (p.1, d))
    (fun k => k.elim (fun d => innerQuestions (p.1, d)) (fun d => outerQuestions (p.1, d)))

theorem nativeQuestions_polytime :
    ComputableInPolyTime nativeQuestions queryInputEncoding namePairEncoding := by
  have hR :
      ComputableInPolyTime (fun p : QuerySetup × ((JobWire × InnerArgs) ⊕ (JobWire × CurveArgs)) =>
        p.2.elim (fun d => innerQuestions (p.1, d)) (fun d => outerQuestions (p.1, d)))
        (encPair querySetupEncoding (encSum innerPayloadEncoding outerPayloadEncoding))
        namePairEncoding :=
    ComputableInPolyTime.sumElimSnd
      (left := fun p d => innerQuestions (p, d))
      (right := fun p d => outerQuestions (p, d))
      innerQuestions_polytime outerQuestions_polytime
  exact ComputableInPolyTime.sumElimSnd
    (left := fun p d => lineQuestions (p, d))
    (right := fun p (d : (JobWire × InnerArgs) ⊕ (JobWire × CurveArgs)) =>
      Sum.elim (fun a => innerQuestions (p, a)) (fun a => outerQuestions (p, a)) d)
    lineQuestions_polytime hR

end Papers.LowTotalDegree.ProjectionPCPFieldBitNativeQuestionWire
