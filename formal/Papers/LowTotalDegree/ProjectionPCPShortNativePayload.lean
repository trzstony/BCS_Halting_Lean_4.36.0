module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeQuestionWire
public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeDrawMembership
public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeDrawDenominator
public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeClauseMasks
public import Papers.LowTotalDegree.ProjectionPCPShortNativeConstraintLoops
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import Mathlib.Tactic

/-! Expand each compact field draw into the exact short-answer ticket
branches. Equality and literal masks use the checked coefficient order,
with one shared auxiliary position on each clause curve. -/

@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPShortNativePayload

open Turing.MultiTapeTM
open ProjectionPCPNativeTicketTable ProjectionPCPShortNativeRowCodec
open ProjectionPCPShortNativeConstraintLoops ProjectionPCPShortNativeBranch
open ProjectionPCPFieldBitNativeNameCodec ProjectionPCPFieldBitNativeDrawSupport
open ProjectionPCPFieldBitNativeDrawMembership ProjectionPCPFieldBitNativeDrawDenominator
open ProjectionPCPFieldBitNativeQuestionWire ProjectionPCPFieldBitNativeClauseMasks
open ProjectionPCPFieldBitNativeLayout ProjectionPCPFieldBitChosenField
open ProjectionPCPFieldBitNativeColumns ProjectionPCPFieldBitNativePointCode
open ProjectionPCPFieldBitNativePowers
open ProjectionPCPShortNativeRead
open ProjectionPCPCompactNativeClausePackets

abbrev Input := (QuerySetup × Counts) × DrawWire

def payloadEncoding : Input ↪ List Bool :=
  encPair (encPair querySetupEncoding countEncoding) drawWireEncoding

def curveIsClause : DrawWire → Bool :=
  Sum.elim (fun _ => false) (Sum.elim (fun p => !p.1.isLeft) (fun p => !p.1.isLeft))

def drawTag : DrawWire → Fin 3 :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 2))

def evaluationWord (p : QueryInput) : Word :=
  p.2.elim (fun a => a.2.2) (fun k => k.elim (fun a => a.2.2)
    (fun _ => p.1.1.2.headD []))

def leftDegree (p : QueryInput) : ℕ :=
  if curveIsClause p.2 then 4 * innerDim (setupLayout p.1) else innerDim (setupLayout p.1)

def leftAux (d : DrawWire) : ℕ := if curveIsClause d then 1 else 0

def fieldBitsOf (p : QuerySetup) : ℕ := p.1.1.2.1

def leftWidth (p : QueryInput) : ℕ :=
  (leftDegree p + 1) * fieldBitsOf p.1 + leftAux p.2

def nativeNames (p : QueryInput) : Key × Key :=
  let nm := nativeQuestions p
  (nameWireEncoding nm.1, nameWireEncoding nm.2)

def eqPayload (p : QueryInput) : EqInput :=
  ((((p.1.1.1.2, evaluationWord p), leftDegree p), leftAux p.2), nativeNames p)

def literalWire (p : QuerySetup × (Key × ℕ)) : CoordinateWire :=
  let i := p.2.2
  let node := p.1.1.2.getD (i + 1) []
  (p.2.1, nativeLiteralMask ((p.1.1.1.2, node), 4 * innerDim (setupLayout p.1)))

def witnessWire (p : QuerySetup × Key) : CoordinateWire :=
  (p.2, nativeWitnessMask (4 * innerDim (setupLayout p.1), fieldBitsOf p.1))

def clauseRowPair (p : QuerySetup × (Key × ℕ)) : RowWire × RowWire :=
  let label := p.2.1
  let clause := p.1.2.getD p.2.2 []
  let b₀ := (clause.getD 0 ([], false)).2
  let b₁ := (clause.getD 1 ([], false)).2
  let b₂ := (clause.getD 2 ([], false)).2
  let w := witnessWire (p.1, label)
  ((2, .inr (.inl (b₀, b₁)), [literalWire (p.1, label, 0), literalWire (p.1, label, 1), w]),
    (2, .inr (.inr b₂), [w, literalWire (p.1, label, 2)]))

def optionalClause (p : QueryInput) : Option (RowWire × RowWire) :=
  if curveIsClause p.2 then (drawJob p.2).getRight?.map (fun j =>
    clauseRowPair (p.1, (nativeNames p).1, j.1)) else none

def denominator (p : Input) : ℕ :=
  onKind ((p.1.2, !(drawJob p.2).isLeft), drawTag p.2)

def emitDraw (p : Input) : Tickets :=
  let q := (p.1.1, p.2)
  let labels := nativeNames q
  let n := setupLayout p.1.1
  let den := denominator p
  emitUniform ((n, labels.1, leftWidth q), den) ++
    emitUniform ((n, labels.2, fieldBitsOf p.1.1), den) ++
      emitConstraints ((n, eqPayload q, optionalClause q), den)

private def lineBranchEncoding : (JobWire × LineArgs) ↪ List Bool :=
  encPair jobWireEncoding lineArgsEncoding
private def innerBranchEncoding : (JobWire × InnerArgs) ↪ List Bool :=
  encPair jobWireEncoding innerArgsEncoding
private def outerBranchEncoding : (JobWire × CurveArgs) ↪ List Bool :=
  encPair jobWireEncoding curveArgsEncoding

theorem drawJob_polytime : ComputableInPolyTime drawJob drawWireEncoding jobWireEncoding := by
  have hL := ComputableInPolyTime.fst jobWireEncoding lineArgsEncoding
  have hI := ComputableInPolyTime.fst jobWireEncoding innerArgsEncoding
  have hO := ComputableInPolyTime.fst jobWireEncoding curveArgsEncoding
  apply (ComputableInPolyTime.sumElim hL (ComputableInPolyTime.sumElim hI hO)).of_enc_eq
  rintro (_ | _ | _) <;> rfl

private theorem jobClause_polytime :
    ComputableInPolyTime (fun j : JobWire => !j.isLeft) jobWireEncoding encBool := by
  have h := ComputableInPolyTime.sumGetRight? (eg := jobWireEncoding)
    (ea := lineWireEncoding) (eb := encPair encNat pointWireEncoding)
    (value := id) .id'
  have hc := (ComputableInDegree.isSome (encPair encNat pointWireEncoding)).computableInPolyTime
  exact (hc.comp h).of_enc_eq (fun j => by cases j <;> rfl)

theorem curveIsClause_polytime :
    ComputableInPolyTime curveIsClause drawWireEncoding encBool := by
  have hI := jobClause_polytime.comp (ComputableInPolyTime.fst jobWireEncoding innerArgsEncoding)
  have hO := jobClause_polytime.comp (ComputableInPolyTime.fst jobWireEncoding curveArgsEncoding)
  unfold curveIsClause drawWireEncoding
  exact ComputableInPolyTime.sumElim (.const false) (ComputableInPolyTime.sumElim hI hO)

theorem drawTag_polytime :
    ComputableInPolyTime drawTag drawWireEncoding (encFinEnum (Fin 3)) := by
  unfold drawTag drawWireEncoding
  exact ComputableInPolyTime.sumElim (.const (0 : Fin 3))
    (ComputableInPolyTime.sumElim (.const (1 : Fin 3)) (.const (2 : Fin 3)))

theorem evaluationWord_polytime :
    ComputableInPolyTime evaluationWord queryInputEncoding encBits := by
  have hL : ComputableInPolyTime (fun p : QuerySetup × (JobWire × LineArgs) => p.2.2.2)
      (encPair querySetupEncoding lineBranchEncoding) encBits := by
    unfold lineBranchEncoding lineArgsEncoding
    fun_prop
  have hI : ComputableInPolyTime (fun p : QuerySetup × (JobWire × InnerArgs) => p.2.2.2)
      (encPair querySetupEncoding innerBranchEncoding) encBits := by
    unfold innerBranchEncoding innerArgsEncoding
    fun_prop
  have hO : ComputableInPolyTime (fun p : QuerySetup × (JobWire × CurveArgs) => p.1.1.2)
      (encPair querySetupEncoding outerBranchEncoding) (encList encBits) := by
    unfold querySetupEncoding ProjectionPCPFieldBitNativeCurvePreparation.commonEncoding
    fun_prop
  have hR := ComputableInPolyTime.sumElimSnd
    (left := fun (_ : QuerySetup) (d : JobWire × InnerArgs) => d.2.2)
    (right := fun (p : QuerySetup) (_ : JobWire × CurveArgs) => p.1.2.headD [])
    hI ((ComputableInPolyTime.headD (encA := encBits) []).comp hO)
  exact ComputableInPolyTime.sumElimSnd
    (left := fun (_ : QuerySetup) (d : JobWire × LineArgs) => d.2.2)
    (right := fun p (d : (JobWire × InnerArgs) ⊕ (JobWire × CurveArgs)) =>
      d.elim (fun a => a.2.2) (fun _ => p.1.2.headD []))
    hL hR

theorem leftDegree_polytime :
    ComputableInPolyTime leftDegree queryInputEncoding encUnary := by
  have hn := setupLayout_polytime.comp
    (ComputableInPolyTime.fst querySetupEncoding drawWireEncoding)
  have hs := innerDim_polytime.comp hn
  exact (curveIsClause_polytime.comp (ComputableInPolyTime.snd _ _)).ite
    (ComputableInPolyTime.unary_mul' (.const 4) hs) hs

theorem leftAux_polytime : ComputableInPolyTime leftAux drawWireEncoding encUnary :=
  curveIsClause_polytime.ite (.const 1) (.const 0)

theorem fieldBitsOf_polytime : ComputableInPolyTime fieldBitsOf querySetupEncoding encUnary := by
  unfold fieldBitsOf querySetupEncoding ProjectionPCPFieldBitNativeCurvePreparation.commonEncoding
    ProjectionPCPFieldBitNativeColumns.fieldPEncoding
  fun_prop

theorem leftWidth_polytime :
    ComputableInPolyTime leftWidth queryInputEncoding encUnary :=
  ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_add' leftDegree_polytime (.const 1))
      (fieldBitsOf_polytime.comp (ComputableInPolyTime.fst _ _)))
    (leftAux_polytime.comp (ComputableInPolyTime.snd _ _))

private theorem nameWireEncoding_polytime :
    ComputableInPolyTime nameWireEncoding nameWireEncoding encBits :=
  .of_eq (fun _ => rfl)

theorem nativeNames_polytime :
    ComputableInPolyTime nativeNames queryInputEncoding (encPair encBits encBits) := by
  have h₀ := nameWireEncoding_polytime.comp
    (ComputableInPolyTime.fst nameWireEncoding nameWireEncoding)
  have h₁ := nameWireEncoding_polytime.comp
    (ComputableInPolyTime.snd nameWireEncoding nameWireEncoding)
  exact (h₀.prod h₁).comp nativeQuestions_polytime

theorem eqPayload_polytime :
    ComputableInPolyTime eqPayload queryInputEncoding eqInputEncoding := by
  have hf : ComputableInPolyTime (fun p : QueryInput => p.1.1.1.2)
      queryInputEncoding ProjectionPCPFieldBitNativeColumns.fieldPEncoding := by
    unfold queryInputEncoding querySetupEncoding
      ProjectionPCPFieldBitNativeCurvePreparation.commonEncoding
    fun_prop
  have hAux := leftAux_polytime.comp (ComputableInPolyTime.snd querySetupEncoding drawWireEncoding)
  exact (((hf.prod evaluationWord_polytime).prod leftDegree_polytime).prod hAux).prod
    nativeNames_polytime

def literalWireInputEncoding : (QuerySetup × (Key × ℕ)) ↪ List Bool :=
  encPair querySetupEncoding (encPair encBits encUnary)

set_option maxHeartbeats 1000000 in
-- Match the nested binary field and target encodings without unfolding evaluator loops.
theorem literalWire_polytime :
    ComputableInPolyTime literalWire literalWireInputEncoding coordEncoding := by
  have hp := ComputableInPolyTime.fst querySetupEncoding (encPair encBits encUnary)
  have ht : ComputableInPolyTime (fun p : QuerySetup × (Key × ℕ) => p.1.1.2)
      literalWireInputEncoding (encList encBits) := by
    unfold literalWireInputEncoding querySetupEncoding
      ProjectionPCPFieldBitNativeCurvePreparation.commonEncoding
    fun_prop
  have hi : ComputableInPolyTime (fun p : QuerySetup × (Key × ℕ) => p.2.2 + 1)
      literalWireInputEncoding encUnary := by
    unfold literalWireInputEncoding
    fun_prop
  have hN : ComputableInPolyTime (fun p : QuerySetup × (Key × ℕ) => p.1.1.2.getD (p.2.2 + 1) [])
      literalWireInputEncoding encBits := by
    exact ComputableInPolyTime.listGetDWithInput ht hi []
  have hf : ComputableInPolyTime (fun p : QuerySetup × (Key × ℕ) => p.1.1.1.2)
      literalWireInputEncoding fieldPEncoding := by
    unfold literalWireInputEncoding querySetupEncoding
      ProjectionPCPFieldBitNativeCurvePreparation.commonEncoding
    fun_prop
  have hD := ComputableInPolyTime.unary_mul' (.const 4)
    (innerDim_polytime.comp (setupLayout_polytime.comp hp))
  have hM := nativeLiteralMask_polytime.comp ((hf.prod hN).prod hD)
  have hK : ComputableInPolyTime (fun p : QuerySetup × (Key × ℕ) => p.2.1)
      literalWireInputEncoding encBits := by unfold literalWireInputEncoding; fun_prop
  exact hK.prod hM

theorem witnessWire_polytime :
    ComputableInPolyTime witnessWire (encPair querySetupEncoding encBits) coordEncoding := by
  have hP := ComputableInPolyTime.fst querySetupEncoding encBits
  have hD := ComputableInPolyTime.unary_mul' (.const 4)
    (innerDim_polytime.comp (setupLayout_polytime.comp hP))
  exact (ComputableInPolyTime.snd _ _).prod
    (nativeWitnessMask_polytime.comp (hD.prod (fieldBitsOf_polytime.comp hP)))

abbrev ClauseInput := QuerySetup × (Key × ℕ)

def clausePayloadEncoding : ClauseInput ↪ List Bool :=
  encPair querySetupEncoding (encPair encBits encNat)

def clauseAt (p : ClauseInput) : Targets := p.1.2.getD p.2.2 []

theorem clauseAt_polytime :
    ComputableInPolyTime clauseAt clausePayloadEncoding (encList targetEncoding) := by
  apply ComputableInPolyTime.listGetD_binary
    (encA := encList targetEncoding) (encL := encList (encList targetEncoding)) []
  · unfold clausePayloadEncoding querySetupEncoding
    fun_prop
  · unfold clausePayloadEncoding
    fun_prop

def clauseSign (p : ClauseInput) (i : ℕ) : Bool := ((clauseAt p).getD i ([], false)).2

theorem clauseSign_polytime (i : ℕ) :
    ComputableInPolyTime (fun p => clauseSign p i) clausePayloadEncoding encBool := by
  apply (ComputableInPolyTime.snd pointWordsEncoding encBool).comp
  exact ComputableInPolyTime.listGetDWithInput clauseAt_polytime (.const i)
    ([], false)

private theorem literalAt_polytime (i : ℕ) :
    ComputableInPolyTime (fun p : ClauseInput => literalWire (p.1, p.2.1, i))
      clausePayloadEncoding coordEncoding := by
  have h0 : ComputableInPolyTime (fun p : ClauseInput => p.1) clausePayloadEncoding
      querySetupEncoding := ComputableInPolyTime.fst _ _
  have h1 : ComputableInPolyTime (fun p : ClauseInput => p.2.1) clausePayloadEncoding encBits := by
    unfold clausePayloadEncoding
    fun_prop
  exact literalWire_polytime.comp (h0.prod (h1.prod (.const i)))

private theorem clauseWitness_polytime :
    ComputableInPolyTime (fun p : ClauseInput => witnessWire (p.1, p.2.1))
      clausePayloadEncoding coordEncoding := by
  apply witnessWire_polytime.comp
  unfold clausePayloadEncoding
  fun_prop

private theorem clauseProductKind_polytime :
    ComputableInPolyTime (fun p : ClauseInput => (.inr (.inl (clauseSign p 0, clauseSign p 1)) :
      KindWire)) clausePayloadEncoding kindEncoding := by
  unfold kindEncoding
  exact (ComputableInPolyTime.sumInr _ _).comp
    ((ComputableInPolyTime.sumInl _ _).comp
      ((clauseSign_polytime 0).prod (clauseSign_polytime 1)))

private theorem clauseZeroKind_polytime :
    ComputableInPolyTime (fun p : ClauseInput => (.inr (.inr (clauseSign p 2)) : KindWire))
      clausePayloadEncoding kindEncoding := by
  unfold kindEncoding
  exact (ComputableInPolyTime.sumInr _ _).comp
    ((ComputableInPolyTime.sumInr _ _).comp (clauseSign_polytime 2))

set_option maxHeartbeats 1000000 in
-- Elaborate the shared framed coordinate lists at their concrete encodings.
private theorem clauseProductPositions_polytime :
    ComputableInPolyTime (fun p : ClauseInput =>
      [literalWire (p.1, p.2.1, 0), literalWire (p.1, p.2.1, 1), witnessWire (p.1, p.2.1)])
      clausePayloadEncoding (encList coordEncoding) := by
  let c := ComputableInPolyTime.cons coordEncoding
  have h0 : ComputableInPolyTime (fun _ : ClauseInput => ([] : List CoordinateWire))
      clausePayloadEncoding (encList coordEncoding) := .const []
  have h1 := c.comp (clauseWitness_polytime.prod h0)
  have h2 := c.comp ((literalAt_polytime 1).prod h1)
  exact c.comp ((literalAt_polytime 0).prod h2)

set_option maxHeartbeats 1000000 in
-- Elaborate the shared framed coordinate lists at their concrete encodings.
private theorem clauseZeroPositions_polytime :
    ComputableInPolyTime (fun p : ClauseInput => [witnessWire (p.1, p.2.1),
      literalWire (p.1, p.2.1, 2)]) clausePayloadEncoding (encList coordEncoding) := by
  let c := ComputableInPolyTime.cons coordEncoding
  have h0 : ComputableInPolyTime (fun _ : ClauseInput => ([] : List CoordinateWire))
      clausePayloadEncoding (encList coordEncoding) := .const []
  have h1 := c.comp ((literalAt_polytime 2).prod h0)
  exact c.comp (clauseWitness_polytime.prod h1)

theorem clauseRowPair_polytime :
    ComputableInPolyTime clauseRowPair clausePayloadEncoding
      (encPair rowWireEncoding rowWireEncoding) := by
  have h : ComputableInPolyTime (fun _ : ClauseInput => (2 : Fin 3))
      clausePayloadEncoding (encFinEnum (Fin 3)) := .const 2
  exact (h.prod (clauseProductKind_polytime.prod clauseProductPositions_polytime)).prod
    (h.prod (clauseZeroKind_polytime.prod clauseZeroPositions_polytime))

theorem optionalClause_polytime :
    ComputableInPolyTime optionalClause queryInputEncoding
      (encOption (encPair rowWireEncoding rowWireEncoding)) := by
  have hJ := drawJob_polytime.comp (ComputableInPolyTime.snd querySetupEncoding drawWireEncoding)
  have hR := ComputableInPolyTime.sumGetRight? (ea := lineWireEncoding)
    (eb := encPair encNat pointWireEncoding) hJ
  have hi : ComputableInPolyTime (fun p : QueryInput × (ℕ × PointWire) =>
      (p.1.1, (nativeNames p.1).1, p.2.1))
      (encPair queryInputEncoding (encPair encNat pointWireEncoding)) clausePayloadEncoding := by
    unfold queryInputEncoding clausePayloadEncoding
    have h := nativeNames_polytime
    fun_prop
  exact (curveIsClause_polytime.comp (ComputableInPolyTime.snd _ _)).ite
    (hR.optionMapWithInput (clauseRowPair_polytime.comp hi)) (.const none)

theorem denominator_polytime :
    ComputableInPolyTime denominator payloadEncoding encNat := by
  have hc : ComputableInPolyTime (fun p : Input => p.1.2) payloadEncoding countEncoding := by
    unfold payloadEncoding
    fun_prop
  have hJ := jobClause_polytime.comp
    (drawJob_polytime.comp (ComputableInPolyTime.snd (encPair querySetupEncoding countEncoding)
      drawWireEncoding))
  have ht := drawTag_polytime.comp
    (ComputableInPolyTime.snd (encPair querySetupEncoding countEncoding) drawWireEncoding)
  exact onKind_polytime.comp ((hc.prod hJ).prod ht)

theorem emitDraw_polytime : ComputableInPolyTime emitDraw payloadEncoding ticketsEncoding := by
  have hQ : ComputableInPolyTime (fun p : Input => (p.1.1, p.2)) payloadEncoding
      queryInputEncoding := by
    unfold payloadEncoding queryInputEncoding
    fun_prop
  have hS : ComputableInPolyTime (fun p : Input => p.1.1) payloadEncoding querySetupEncoding := by
    unfold payloadEncoding
    fun_prop
  have hn := setupLayout_polytime.comp hS
  have hN := nativeNames_polytime.comp hQ
  have hl := (ComputableInPolyTime.fst encBits encBits).comp hN
  have hr := (ComputableInPolyTime.snd encBits encBits).comp hN
  have hL := emitUniform_polytime.comp
    ((hn.prod (hl.prod (leftWidth_polytime.comp hQ))).prod denominator_polytime)
  have hR := emitUniform_polytime.comp
    ((hn.prod (hr.prod (fieldBitsOf_polytime.comp hS))).prod denominator_polytime)
  have hC := emitConstraints_polytime.comp
    ((hn.prod ((eqPayload_polytime.comp hQ).prod (optionalClause_polytime.comp hQ))).prod
      denominator_polytime)
  exact ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' hL hR) hC


end Papers.LowTotalDegree.ProjectionPCPShortNativePayload
