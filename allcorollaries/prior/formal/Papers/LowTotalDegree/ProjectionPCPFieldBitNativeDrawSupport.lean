module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeNameCodec
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import Mathlib.Tactic

/-! The literal private field-draw tuples, with each forced-node
exclusion performed before the sampler forms its Cartesian support. -/

@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitNativeDrawSupport

open Turing.MultiTapeTM ProjectionPCPFieldBitNativeNameCodec

private theorem listProduct_polytime {A B : Type} (a : A ↪ List Bool) (b : B ↪ List Bool) :
    ComputableInPolyTime (fun p : List A × List B => p.1.product p.2)
      (encPair (encList a) (encList b)) (encList (encPair a b)) := by
  unfold List.product
  apply ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.fst _ _)
  apply ComputableInPolyTime.mapWithInput
  · exact (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  · exact ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
      (ComputableInPolyTime.snd _ _)

abbrev JobInput := (List LineWire × ℕ) × List PointWire

def jobInputEncoding : JobInput ↪ List Bool :=
  encPair (encPair (encList lineWireEncoding) encUnary) (encList pointWireEncoding)

def clauseJobs (p : JobInput) : List JobWire :=
  ((List.range p.1.2).product p.2).map Sum.inr

theorem clauseJobs_polytime :
    ComputableInPolyTime clauseJobs jobInputEncoding (encList jobWireEncoding) := by
  have h₀ : ComputableInPolyTime (fun p : JobInput => (List.range p.1.2, p.2))
      jobInputEncoding (encPair (encList encUnary) (encList pointWireEncoding)) := by
    unfold jobInputEncoding
    fun_prop
  have h₁ : ComputableInPolyTime (Sum.inr : ℕ × PointWire → JobWire)
      (encPair encUnary pointWireEncoding) jobWireEncoding := by
    unfold jobWireEncoding
    apply (ComputableInPolyTime.sumInr lineWireEncoding (encPair encNat pointWireEncoding)).comp
    exact (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.fst _ _)).prod
      (ComputableInPolyTime.snd _ _)
  exact (ComputableInPolyTime.map h₁).comp ((listProduct_polytime _ _).comp h₀)

def jobs (p : JobInput) : List JobWire := p.1.1.map Sum.inl ++ clauseJobs p

theorem jobs_polytime : ComputableInPolyTime jobs jobInputEncoding (encList jobWireEncoding) := by
  unfold jobs
  apply ComputableInPolyTime.listAppend' _ clauseJobs_polytime
  have hL : ComputableInPolyTime (fun p : JobInput => p.1.1)
      jobInputEncoding (encList lineWireEncoding) := by
    unfold jobInputEncoding
    fun_prop
  have hf : ComputableInPolyTime (Sum.inl : LineWire → JobWire) lineWireEncoding jobWireEncoding :=
    ComputableInPolyTime.sumInl lineWireEncoding (encPair encNat pointWireEncoding)
  exact (ComputableInPolyTime.map hf).comp hL

abbrev LineArgs := LineWire × Word
abbrev CurveArgs := Word × PointWire
abbrev InnerArgs := CurveArgs × Word
abbrev DrawWire := (JobWire × LineArgs) ⊕ ((JobWire × InnerArgs) ⊕ (JobWire × CurveArgs))
abbrev Context := (List LineWire × List Word) × List PointWire
abbrev DrawInput := Context × JobWire

def lineArgsEncoding : LineArgs ↪ List Bool := encPair lineWireEncoding encBits
def curveArgsEncoding : CurveArgs ↪ List Bool := encPair encBits pointWireEncoding
def innerArgsEncoding : InnerArgs ↪ List Bool := encPair curveArgsEncoding encBits

def drawWireEncoding : DrawWire ↪ List Bool :=
  encSum (encPair jobWireEncoding lineArgsEncoding)
    (encSum (encPair jobWireEncoding innerArgsEncoding) (encPair jobWireEncoding curveArgsEncoding))

def contextEncoding : Context ↪ List Bool :=
  encPair (encPair (encList lineWireEncoding) (encList encBits)) (encList pointWireEncoding)
def drawInputEncoding : DrawInput ↪ List Bool := encPair contextEncoding jobWireEncoding

def outerAllowed (p : DrawInput) : List Word :=
  p.1.1.2.drop (if p.2.isLeft then 0 else 3)

def innerAllowed (p : DrawInput) : List Word :=
  p.1.1.2.drop (if p.2.isLeft then 1 else 4)

private theorem jobIsLine_polytime :
    ComputableInPolyTime (fun p : DrawInput => p.2.isLeft) drawInputEncoding encBool := by
  have h : ComputableInPolyTime (fun p : DrawInput => p.2) drawInputEncoding jobWireEncoding :=
    ComputableInPolyTime.snd _ _
  have hL := ComputableInPolyTime.sumGetLeft? h
  exact ((ComputableInDegree.isSome lineWireEncoding).computableInPolyTime.comp hL).of_enc_eq
    (fun p => by obtain ⟨x, j⟩ := p; cases j <;> rfl)

theorem outerAllowed_polytime :
    ComputableInPolyTime outerAllowed drawInputEncoding (encList encBits) := by
  have hv : ComputableInPolyTime (fun p : DrawInput => p.1.1.2)
      drawInputEncoding (encList encBits) := by
    unfold drawInputEncoding contextEncoding
    fun_prop
  exact ComputableInPolyTime.listDropWithInput hv (jobIsLine_polytime.ite (.const 0) (.const 3))

theorem innerAllowed_polytime :
    ComputableInPolyTime innerAllowed drawInputEncoding (encList encBits) := by
  have hv : ComputableInPolyTime (fun p : DrawInput => p.1.1.2)
      drawInputEncoding (encList encBits) := by
    unfold drawInputEncoding contextEncoding
    fun_prop
  exact ComputableInPolyTime.listDropWithInput hv (jobIsLine_polytime.ite (.const 1) (.const 4))

def lineArgs (p : DrawInput) : List LineArgs := p.1.1.1.product p.1.1.2
def curveArgs (p : DrawInput) : List CurveArgs := (outerAllowed p).product p.1.2
def innerArgs (p : DrawInput) : List InnerArgs := (curveArgs p).product (innerAllowed p)

theorem lineArgs_polytime :
    ComputableInPolyTime lineArgs drawInputEncoding (encList lineArgsEncoding) := by
  apply (listProduct_polytime _ _).comp
  unfold drawInputEncoding contextEncoding
  fun_prop

theorem curveArgs_polytime :
    ComputableInPolyTime curveArgs drawInputEncoding (encList curveArgsEncoding) := by
  have h : ComputableInPolyTime (fun p : DrawInput => p.1.2) drawInputEncoding
      (encList pointWireEncoding) := by
    unfold drawInputEncoding contextEncoding
    fun_prop
  exact (listProduct_polytime _ _).comp (outerAllowed_polytime.prod h)

theorem innerArgs_polytime :
    ComputableInPolyTime innerArgs drawInputEncoding (encList innerArgsEncoding) :=
  (listProduct_polytime _ _).comp (curveArgs_polytime.prod innerAllowed_polytime)

def drawsAt (p : DrawInput) : List DrawWire :=
  ((lineArgs p).map (fun x => .inl (p.2, x)) ++
    (innerArgs p).map (fun x => .inr (.inl (p.2, x)))) ++
      (curveArgs p).map (fun x => .inr (.inr (p.2, x)))

theorem drawsAt_polytime :
    ComputableInPolyTime drawsAt drawInputEncoding (encList drawWireEncoding) := by
  unfold drawsAt
  apply ComputableInPolyTime.listAppend'
  · apply ComputableInPolyTime.listAppend'
    · apply ComputableInPolyTime.mapWithInput lineArgs_polytime
      unfold drawInputEncoding drawWireEncoding
      fun_prop
    · apply ComputableInPolyTime.mapWithInput innerArgs_polytime
      unfold drawInputEncoding drawWireEncoding
      fun_prop
  · apply ComputableInPolyTime.mapWithInput curveArgs_polytime
    unfold drawInputEncoding drawWireEncoding
    fun_prop

def draws (p : Context × List JobWire) : List DrawWire := p.2.flatMap (fun j => drawsAt (p.1, j))

theorem draws_polytime :
    ComputableInPolyTime draws (encPair contextEncoding (encList jobWireEncoding))
      (encList drawWireEncoding) := by
  unfold draws
  apply ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.snd _ _)
  apply drawsAt_polytime.comp
  unfold drawInputEncoding
  fun_prop

theorem lineArgs_mem (p : DrawInput) (l : LineWire) (t : Word) :
    (l, t) ∈ lineArgs p ↔ l ∈ p.1.1.1 ∧ t ∈ p.1.1.2 :=
  List.mem_product

theorem curveArgs_mem (p : DrawInput) (t : Word) (w : PointWire) :
    (t, w) ∈ curveArgs p ↔ t ∈ outerAllowed p ∧ w ∈ p.1.2 :=
  List.mem_product

theorem innerArgs_mem (p : DrawInput) (t u : Word) (w : PointWire) :
    ((t, w), u) ∈ innerArgs p ↔
      t ∈ outerAllowed p ∧ w ∈ p.1.2 ∧ u ∈ innerAllowed p := by
  exact (show ((t, w), u) ∈ (curveArgs p).product (innerAllowed p) ↔
      (t, w) ∈ curveArgs p ∧ u ∈ innerAllowed p from List.mem_product).trans
    ((and_congr (curveArgs_mem p t w) Iff.rfl).trans and_assoc)

end Papers.LowTotalDegree.ProjectionPCPFieldBitNativeDrawSupport
