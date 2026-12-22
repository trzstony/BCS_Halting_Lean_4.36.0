module

public import Papers.LowTotalDegree.ProjectionPCPShortNativeBranch
public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeCoefficientMasks
import Mathlib.Tactic

/-! Native expansion of a field draw into its parity and optional clause
coin tickets. Repeated equality tickets are preserved, including the
degenerate no-clause case where all four choices are equality. -/

@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPShortNativeConstraintLoops

open Turing.MultiTapeTM ProjectionPCPNativeTicketTable ProjectionPCPShortNativeRead
open ProjectionPCPShortNativeRowCodec ProjectionPCPShortNativeBranch
open ProjectionPCPFieldBitNativePowers ProjectionPCPFieldBitNativeColumns
open ProjectionPCPFieldBitNativeCoefficientMasks ProjectionPCPFieldBitNativeMaskWords

abbrev EqInput := (PowerInput × ℕ) × (Key × Key)

def eqInputEncoding : EqInput ↪ List Bool :=
  encPair (encPair powerEncoding encUnary) (encPair encBits encBits)

def equalityRow (p : EqInput × List Bool) : RowWire :=
  let r := p.2
  let l := nativeCoefficientMask ((p.1.1.1, r), p.1.1.2)
  (2, .inl true, [(p.1.2.1, l), (p.1.2.2, r)])

theorem equalityRow_polytime :
    ComputableInPolyTime equalityRow (encPair eqInputEncoding encBits) rowWireEncoding := by
  have hp : ComputableInPolyTime (fun p : EqInput × List Bool => ((p.1.1.1, p.2), p.1.1.2))
      (encPair eqInputEncoding encBits) inputEncoding := by
    unfold eqInputEncoding inputEncoding
    fun_prop
  have hl := nativeCoefficientMask_polytime.comp hp
  have ha : ComputableInPolyTime (fun p : EqInput × List Bool => p.1.2.1)
      (encPair eqInputEncoding encBits) encBits := by
    unfold eqInputEncoding
    fun_prop
  have hb : ComputableInPolyTime (fun p : EqInput × List Bool => p.1.2.2)
      (encPair eqInputEncoding encBits) encBits := by
    unfold eqInputEncoding
    fun_prop
  have hr := ComputableInPolyTime.snd eqInputEncoding encBits
  have h0 : ComputableInPolyTime (fun _ : EqInput × List Bool => ([] : List CoordinateWire))
      (encPair eqInputEncoding encBits) (encList coordEncoding) := .const []
  let consP := ComputableInPolyTime.cons coordEncoding
  have h1 := consP.comp ((hb.prod hr).prod h0)
  have h2 := consP.comp ((ha.prod hl).prod h1)
  exact (ComputableInPolyTime.const (2 : Fin 3)).prod
    ((ComputableInPolyTime.const (.inl true : KindWire)).prod h2)

abbrev LoopInput := (ℕ × (EqInput × Option (RowWire × RowWire))) × ℕ

def loopInputEncoding : LoopInput ↪ List Bool :=
  encPair (encPair encUnary (encPair eqInputEncoding
    (encOption (encPair rowWireEncoding rowWireEncoding)))) encNat

def rowChoices {A : Type} (p : A × Option (A × A)) : List A :=
  p.2.elim [p.1, p.1, p.1, p.1] (fun r => [p.1, p.1, r.1, r.2])

def clauseInput (p : LoopInput × List Bool) : RowWire × Option (RowWire × RowWire) :=
  (equalityRow (p.1.1.2.1, p.2), p.1.1.2.2)

def clauseChoices : LoopInput × List Bool → List RowWire := rowChoices ∘ clauseInput

private theorem fourRows_polytime {A B : Type} {enc : A ↪ List Bool} (e : B ↪ List Bool)
    {a b c d : A → B}
    (ha : ComputableInPolyTime a enc e) (hb : ComputableInPolyTime b enc e)
    (hc : ComputableInPolyTime c enc e) (hd : ComputableInPolyTime d enc e) :
    ComputableInPolyTime (fun p => [a p, b p, c p, d p]) enc (encList e) := by
  let consP := ComputableInPolyTime.cons e
  have h0 : ComputableInPolyTime (fun _ : A => ([] : List B)) enc (encList e) := .const []
  have h1 := consP.comp (hd.prod h0)
  have h2 := consP.comp (hc.prod h1)
  have h3 := consP.comp (hb.prod h2)
  exact consP.comp (ha.prod h3)

private theorem rowChoices_polytime {A : Type} (e : A ↪ List Bool) :
    ComputableInPolyTime rowChoices (encPair e (encOption (encPair e e))) (encList e) := by
  let ep := encPair e (encOption (encPair e e))
  have hA : ComputableInPolyTime (fun p : A × Option (A × A) => p.1) ep e :=
    ComputableInPolyTime.fst _ _
  have hB : ComputableInPolyTime (fun p : A × Option (A × A) => p.2) ep
      (encOption (encPair e e)) := ComputableInPolyTime.snd _ _
  have hC := hA.comp (ComputableInPolyTime.fst ep (encPair e e))
  have hD := (ComputableInPolyTime.fst e e).comp (ComputableInPolyTime.snd ep (encPair e e))
  have hE := (ComputableInPolyTime.snd e e).comp (ComputableInPolyTime.snd ep (encPair e e))
  exact hB.optionElimWithInput (body := fun p r => [p.1, p.1, r.1, r.2])
    (fourRows_polytime e hA hA hA hA) (fourRows_polytime e hC hC hD hE)

theorem clauseInput_polytime :
    ComputableInPolyTime clauseInput (encPair loopInputEncoding encBits)
      (encPair rowWireEncoding (encOption (encPair rowWireEncoding rowWireEncoding))) := by
  have he : ComputableInPolyTime (fun p : LoopInput × List Bool => (p.1.1.2.1, p.2))
      (encPair loopInputEncoding encBits) (encPair eqInputEncoding encBits) := by
    unfold loopInputEncoding
    fun_prop
  have hc : ComputableInPolyTime (fun p : LoopInput × List Bool => p.1.1.2.2)
      (encPair loopInputEncoding encBits)
      (encOption (encPair rowWireEncoding rowWireEncoding)) := by
    unfold loopInputEncoding
    fun_prop
  exact (equalityRow_polytime.comp he).prod hc

theorem clauseChoices_polytime :
    ComputableInPolyTime clauseChoices (encPair loopInputEncoding encBits)
      (encList rowWireEncoding) :=
  ComputableInPolyTime.comp (f := rowChoices) (g := clauseInput)
    (rowChoices_polytime rowWireEncoding) clauseInput_polytime

abbrev CaseInput := (ℕ × RowWire) × ℕ

def caseInputEncoding : CaseInput ↪ List Bool :=
  encPair (encPair encUnary rowWireEncoding) encNat

def caseOccurrenceDen (p : CaseInput) : ℕ := p.2 * p.1.2.2.2.length

theorem caseOccurrenceDen_polytime :
    ComputableInPolyTime caseOccurrenceDen caseInputEncoding encNat := by
  have hp : ComputableInPolyTime (fun p : CaseInput => p.1.2.2.2)
      caseInputEncoding (encList coordEncoding) := by
    unfold caseInputEncoding rowWireEncoding
    fun_prop
  have hn := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list coordEncoding).comp hp)
  exact ComputableInPolyTime.binary_mul' (ComputableInPolyTime.snd _ _) hn

def expandCase (p : CaseInput) : Tickets :=
  emitTested (p.1.2, p.2) ++ p.1.2.2.2.flatMap (fun c =>
    emitRepair ((p.1.1, c), caseOccurrenceDen p))

theorem expandCase_polytime :
    ComputableInPolyTime expandCase caseInputEncoding ticketsEncoding := by
  unfold expandCase
  apply ComputableInPolyTime.listAppend'
  · apply emitTested_polytime.comp
    unfold caseInputEncoding
    fun_prop
  · apply ComputableInPolyTime.flatMapWithInput
    · unfold caseInputEncoding rowWireEncoding
      fun_prop
    · apply emitRepair_polytime.comp
      have hp : ComputableInPolyTime (fun p : CaseInput × CoordinateWire => (p.1.1.1, p.2))
          (encPair caseInputEncoding coordEncoding) (encPair encUnary coordEncoding) := by
        unfold caseInputEncoding
        fun_prop
      exact hp.prod (caseOccurrenceDen_polytime.comp (ComputableInPolyTime.fst _ _))

def rightMasks (p : LoopInput) : List (List Bool) :=
  maskWords (p.1.1, p.1.2.1.1.1.1.1.1)

theorem rightMasks_polytime :
    ComputableInPolyTime rightMasks loopInputEncoding (encList encBits) := by
  apply maskWords_polytime.comp
  unfold loopInputEncoding eqInputEncoding powerEncoding fieldPEncoding
  fun_prop

def parityCoinDen (p : LoopInput) : ℕ := p.2 * (rightMasks p).length * 4

theorem parityCoinDen_polytime :
    ComputableInPolyTime parityCoinDen loopInputEncoding encNat := by
  have hn := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list encBits).comp rightMasks_polytime)
  exact ComputableInPolyTime.binary_mul'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.snd _ _) hn) (.const 4)

def expandMask (p : LoopInput × List Bool) : Tickets :=
  (clauseChoices p).flatMap (fun r => expandCase ((p.1.1.1, r), parityCoinDen p.1))

theorem expandMask_polytime :
    ComputableInPolyTime expandMask (encPair loopInputEncoding encBits) ticketsEncoding := by
  unfold expandMask
  apply ComputableInPolyTime.flatMapWithInput clauseChoices_polytime
  apply expandCase_polytime.comp
  have hp : ComputableInPolyTime
      (fun p : (LoopInput × List Bool) × RowWire => (p.1.1.1.1, p.2))
      (encPair (encPair loopInputEncoding encBits) rowWireEncoding)
        (encPair encUnary rowWireEncoding) := by
    unfold loopInputEncoding
    fun_prop
  exact hp.prod (parityCoinDen_polytime.comp
    ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))

def emitConstraints (p : LoopInput) : Tickets :=
  (rightMasks p).flatMap (fun v => expandMask (p, v))

theorem emitConstraints_polytime :
    ComputableInPolyTime emitConstraints loopInputEncoding ticketsEncoding :=
  ComputableInPolyTime.flatMapWithInput rightMasks_polytime expandMask_polytime

end Papers.LowTotalDegree.ProjectionPCPShortNativeConstraintLoops
