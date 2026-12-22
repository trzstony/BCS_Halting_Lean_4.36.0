module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeScalarRelation
public import Papers.LowTotalDegree.ProjectionPCPFieldBitNoisePacking
import Mathlib.Tactic

/-! Direct native evaluation of one coordinate of a sampled curve.
All factors are scalar field packets. The equals test omits the basis
node from its own Lagrange product without changing the sampled law. -/

@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitNativeCurveScalar

open Turing.MultiTapeTM Papers.LowTotalDegree.Tuple
open ProjectionPCPFieldBitNativeLagrangeFactor

abbrev Words := List (List Bool)
abbrev Nodes := List (List Bool × List Bool)
abbrev Params := (ℕ × NativeFieldParams) × List Bool
abbrev Query := Params × (Nodes × List Bool)

def paramsEncoding : Params ↪ List Bool :=
  encPair (encPair encUnary nativeFieldParamsEncoding) encBits

def queryEncoding : Query ↪ List Bool :=
  encPair paramsEncoding (encPair (encList (encPair encBits encBits)) encBits)

def factorOn (p : (Params × List Bool) × List Bool) : List Bool :=
  if p.1.2 == p.2 then nativeBinaryOne p.1.1.1.2.1
  else nativeFactor ((p.1.1.1.1, p.1.1.1.2.2), p.1.1.2, p.1.2, p.2)

def factorOnEncoding : ((Params × List Bool) × List Bool) ↪ List Bool :=
  encPair (encPair paramsEncoding encBits) encBits

theorem factorOn_polytime : ComputableInPolyTime factorOn factorOnEncoding encBits := by
  have h₀ : ComputableInPolyTime
      (fun p : (Params × List Bool) × List Bool => p.1.2 == p.2)
      factorOnEncoding encBool := by
    unfold factorOnEncoding
    fun_prop
  have h₁ : ComputableInPolyTime
      (fun p : (Params × List Bool) × List Bool => p.1.1.1.2.1)
      factorOnEncoding encUnary := by
    unfold factorOnEncoding paramsEncoding nativeFieldParamsEncoding
    fun_prop
  have h₂ : ComputableInPolyTime
      (fun p : (Params × List Bool) × List Bool =>
        ((p.1.1.1.1, p.1.1.1.2.2), p.1.1.2, p.1.2, p.2)) factorOnEncoding inputEncoding := by
    unfold factorOnEncoding paramsEncoding inputEncoding nativeFieldParamsEncoding
    fun_prop
  exact h₀.ite (nativeBinaryOne_polytime.comp h₁) (nativeFactor_polytime.comp h₂)

def weight (p : (Params × Words) × List Bool) : List Bool :=
  nativeFieldFold ((true, p.1.1.1.2), p.1.2.map (fun b => factorOn ((p.1.1, p.2), b)))

def weightEncoding : ((Params × Words) × List Bool) ↪ List Bool :=
  encPair (encPair paramsEncoding (encList encBits)) encBits

theorem weight_polytime : ComputableInPolyTime weight weightEncoding encBits := by
  apply nativeFieldFold_polytime.comp
  have h₀ : ComputableInPolyTime
      (fun p : (Params × Words) × List Bool => (true, p.1.1.1.2))
      weightEncoding nativeFieldFoldContextEncoding := by
    unfold nativeFieldFoldContextEncoding weightEncoding paramsEncoding
    fun_prop
  apply h₀.prod
  apply ComputableInPolyTime.mapWithInput
  · unfold weightEncoding
    fun_prop
  · apply factorOn_polytime.comp
    unfold factorOnEncoding weightEncoding
    fun_prop

def contribution (p : (Params × Words) × (List Bool × List Bool)) : List Bool :=
  nativeBinaryFieldMul (p.1.1.1.2.2, p.2.2, weight (p.1, p.2.1))

def contributionEncoding : ((Params × Words) × (List Bool × List Bool)) ↪ List Bool :=
  encPair (encPair paramsEncoding (encList encBits)) (encPair encBits encBits)

theorem contribution_polytime :
    ComputableInPolyTime contribution contributionEncoding encBits := by
  have h₀ : ComputableInPolyTime
      (fun p : (Params × Words) × (List Bool × List Bool) => p.1.1.1.2.2)
      contributionEncoding encBits := by
    unfold contributionEncoding paramsEncoding nativeFieldParamsEncoding
    fun_prop
  have h₁ : ComputableInPolyTime
      (fun p : (Params × Words) × (List Bool × List Bool) => p.2.2)
      contributionEncoding encBits := by
    unfold contributionEncoding
    fun_prop
  have h₂ : ComputableInPolyTime
      (fun p : (Params × Words) × (List Bool × List Bool) => (p.1, p.2.1))
      contributionEncoding weightEncoding := by
    unfold contributionEncoding weightEncoding
    fun_prop
  exact nativeBinaryFieldMul_polytime.comp (h₀.prod (h₁.prod (weight_polytime.comp h₂)))

def fromNode (p : Query) : Words :=
  p.2.1.map (fun nv => contribution ((p.1, p.2.1.map Prod.fst), nv))

theorem fromNode_polytime : ComputableInPolyTime fromNode queryEncoding (encList encBits) := by
  unfold fromNode
  apply ComputableInPolyTime.mapWithInput
  · unfold queryEncoding
    fun_prop
  · apply contribution_polytime.comp
    unfold contributionEncoding queryEncoding
    fun_prop

def nodalValue (p : Params × Words) : List Bool :=
  nativeFieldFold ((true, p.1.1.2), p.2.map (fun b => nativeResidueAddition (p.1.2, b)))

theorem nodalValue_polytime :
    ComputableInPolyTime nodalValue (encPair paramsEncoding (encList encBits)) encBits := by
  apply nativeFieldFold_polytime.comp
  have h₀ : ComputableInPolyTime (fun p : Params × Words => (true, p.1.1.2))
      (encPair paramsEncoding (encList encBits)) nativeFieldFoldContextEncoding := by
    unfold nativeFieldFoldContextEncoding paramsEncoding
    fun_prop
  apply h₀.prod
  apply ComputableInPolyTime.mapWithInput (ComputableInPolyTime.snd _ _)
  unfold nativeResidueAddition paramsEncoding
  apply ComputableInPolyTime.bitsZipWithInput Bool.xor <;> fun_prop

def fromNoise (p : Query) : List Bool :=
  nativeBinaryFieldMul (p.1.1.2.2, p.2.2, nodalValue (p.1, p.2.1.map Prod.fst))

theorem fromNoise_polytime : ComputableInPolyTime fromNoise queryEncoding encBits := by
  have h : ComputableInPolyTime (fun p : Query => (p.1, p.2.1.map Prod.fst))
      queryEncoding (encPair paramsEncoding (encList encBits)) := by
    unfold queryEncoding
    fun_prop
  have hn := nodalValue_polytime.comp h
  apply nativeBinaryFieldMul_polytime.comp
  unfold nativeMulEncoding queryEncoding paramsEncoding nativeFieldParamsEncoding
  fun_prop

def nativeCurveScalar (p : Query) : List Bool :=
  nativeFieldFold ((false, p.1.1.2), fromNoise p :: fromNode p)

theorem nativeCurveScalar_polytime :
    ComputableInPolyTime nativeCurveScalar queryEncoding encBits := by
  apply nativeFieldFold_polytime.comp
  have h₀ : ComputableInPolyTime (fun p : Query => (false, p.1.1.2))
      queryEncoding nativeFieldFoldContextEncoding := by
    unfold nativeFieldFoldContextEncoding queryEncoding paramsEncoding
    fun_prop
  apply h₀.prod
  have h₁ := fromNode_polytime
  have h₂ := fromNoise_polytime
  fun_prop

end Papers.LowTotalDegree.ProjectionPCPFieldBitNativeCurveScalar
