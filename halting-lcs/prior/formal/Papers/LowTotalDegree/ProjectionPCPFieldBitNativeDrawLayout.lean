module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeDrawSupport
public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeLines
public import Papers.LowTotalDegree.ProjectionPCPCompactNativeGrid
import Mathlib.Tactic

/-! The numerical PCP input already produces the actual finite ranges
of private field draws. The following row stage evaluates these tuples
and expands the short-answer coins. -/

@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitNativeDrawLayout

open Turing.MultiTapeTM Cslib.Logic.PL Cslib.Complexity SAT
open ProjectionPCPCompactGame ProjectionPCPCompactNativeGrid
open ProjectionPCPFieldBitNativeNameCodec ProjectionPCPFieldBitNativeDrawSupport
open ProjectionPCPFieldBitNativeLineCandidates ProjectionPCPFieldBitNativeLines
open ProjectionPCPFieldBitNativeModulus ProjectionPCPFieldBitNativeAmbient

abbrev LayoutInput := (ℕ × ℕ) × List Bool

def layoutEncoding : LayoutInput ↪ List Bool := encPair (encPair encUnary encUnary) encBits

def keyInput (b : Bool) (p : LayoutInput) : Input := ((p.1.1, b), p.2)

theorem keyInput_polytime (b : Bool) :
    ComputableInPolyTime (keyInput b) layoutEncoding inputEncoding := by
  unfold keyInput layoutEncoding inputEncoding
  fun_prop

def innerLinesFor : LayoutInput → List LineWire := nativeLines ∘ keyInput true

def layoutSize (p : LayoutInput) : ℕ := p.1.1

theorem layoutSize_polytime : ComputableInPolyTime layoutSize layoutEncoding encUnary := by
  unfold layoutSize layoutEncoding
  fun_prop

def fieldWordsFor : LayoutInput → List Word := chosenFieldWords ∘ layoutSize

theorem fieldWordsFor_polytime :
    ComputableInPolyTime fieldWordsFor layoutEncoding (encList encBits) :=
  ComputableInPolyTime.comp (f := chosenFieldWords) (g := layoutSize)
    chosenFieldWords_polytime layoutSize_polytime

def innerPointInput (p : LayoutInput) : ℕ × Bool := (layoutSize p, true)

theorem innerPointInput_polytime :
    ComputableInPolyTime innerPointInput layoutEncoding (encPair encUnary encBool) :=
  layoutSize_polytime.prod (.const true)

def innerPointsFor : LayoutInput → List PointWire := ambientPoints ∘ innerPointInput

theorem innerPointsFor_polytime :
    ComputableInPolyTime innerPointsFor layoutEncoding (encList pointWireEncoding) :=
  ComputableInPolyTime.comp (f := ambientPoints) (g := innerPointInput)
    ambientPoints_polytime innerPointInput_polytime

theorem innerLinesFor_polytime :
    ComputableInPolyTime innerLinesFor layoutEncoding (encList lineWireEncoding) :=
  ComputableInPolyTime.comp (f := nativeLines) (g := keyInput true)
    nativeLines_polytime (keyInput_polytime true)

def context (p : LayoutInput) : Context :=
  ((innerLinesFor p, fieldWordsFor p), innerPointsFor p)

theorem context_polytime :
    ComputableInPolyTime context layoutEncoding contextEncoding :=
  (innerLinesFor_polytime.prod fieldWordsFor_polytime).prod innerPointsFor_polytime

def jobInput (p : LayoutInput) : JobInput :=
  ((nativeLines (keyInput false p), p.1.2), ambientPoints (p.1.1, false))

theorem jobInput_polytime :
    ComputableInPolyTime jobInput layoutEncoding jobInputEncoding := by
  have h₀ : ComputableInPolyTime (fun p : LayoutInput => p.1.1) layoutEncoding encUnary := by
    unfold layoutEncoding
    fun_prop
  have h₁ : ComputableInPolyTime (fun p : LayoutInput => p.1.2) layoutEncoding encUnary := by
    unfold layoutEncoding
    fun_prop
  have h₂ := nativeLines_polytime.comp (keyInput_polytime false)
  have h₃ := ambientPoints_polytime.comp (h₀.prod (.const false))
  exact (h₂.prod h₁).prod h₃

def fullContext (p : LayoutInput) : Context × List JobWire :=
  (context p, jobs (jobInput p))

private theorem fullContext_polytime :
    ComputableInPolyTime fullContext layoutEncoding
      (encPair contextEncoding (encList jobWireEncoding)) := by
  have hj : ComputableInPolyTime (fun p => jobs (jobInput p)) layoutEncoding
      (encList jobWireEncoding) :=
    ComputableInPolyTime.comp (f := jobs) (g := jobInput) jobs_polytime jobInput_polytime
  exact context_polytime.prod hj

def layoutDraws : LayoutInput → List DrawWire := draws ∘ fullContext

theorem layoutDraws_polytime :
    ComputableInPolyTime layoutDraws layoutEncoding (encList drawWireEncoding) :=
  ComputableInPolyTime.comp (f := draws) (g := fullContext) draws_polytime fullContext_polytime

def formulaModulus : CNF ℕ → Option (List Bool) := chosenModulus ∘ size

def formulaLayout (p : CNF ℕ × List Bool) : LayoutInput := ((size p.1, p.1.length), p.2)

def formulaDrawsForModulus : CNF ℕ × List Bool → List DrawWire := layoutDraws ∘ formulaLayout

def formulaDraws (φ : CNF ℕ) : List DrawWire :=
  (formulaModulus φ).elim [] (fun m => formulaDrawsForModulus (φ, m))

set_option maxHeartbeats 900000 in
-- The padded layout and option branch use the same fixed framed encoding.
theorem formulaDraws_polytime :
    ComputableInPolyTime formulaDraws encCNF (encList drawWireEncoding) := by
  have hℓ : ComputableInPolyTime (fun φ : CNF ℕ => φ.length) encCNF encUnary := by
    unfold encCNF
    fun_prop
  have h₀ : ComputableInPolyTime formulaLayout (encPair encCNF encBits) layoutEncoding :=
    ((size_polytime.prod hℓ).comp (ComputableInPolyTime.fst _ _)).prod
      (ComputableInPolyTime.snd _ _)
  have hM : ComputableInPolyTime formulaModulus encCNF (encOption encBits) :=
    ComputableInPolyTime.comp (f := chosenModulus) (g := size) chosenModulus_polytime size_polytime
  have hL : ComputableInPolyTime formulaDrawsForModulus (encPair encCNF encBits)
      (encList drawWireEncoding) :=
    ComputableInPolyTime.comp (f := layoutDraws) (g := formulaLayout) layoutDraws_polytime h₀
  exact ComputableInPolyTime.optionElimWithInput (value := formulaModulus)
    (body := fun φ m => formulaDrawsForModulus (φ, m)) hM (.const []) hL

end Papers.LowTotalDegree.ProjectionPCPFieldBitNativeDrawLayout
