module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeCurveVector
public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeMoments
public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeLayout
public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeModulus
import Mathlib.Tactic

/-! Prepare the raw scalar-field inputs for the actual outer and inner
curve checks. The inner clause targets are the same four Frobenius
moment vectors as in the semantic sampler. -/

@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitNativeCurvePreparation

open Turing.MultiTapeTM
open Papers.LowTotalDegree.Tuple
open ProjectionPCPFieldBitNativePointCode ProjectionPCPFieldBitNativeMoments
open ProjectionPCPFieldBitNativeColumns ProjectionPCPFieldBitNativePowers
open ProjectionPCPFieldBitNativeCurveScalar ProjectionPCPFieldBitNativeCurveVector
open ProjectionPCPFieldBitNativeLayout ProjectionPCPFieldBitChosenField
open ProjectionPCPFieldBitNativeModulus

abbrev Common := (ℕ × FieldP) × List (List Bool)
abbrev InnerInput := Common × (Bool × (List Bool × (PointWords × List Bool)))

def commonEncoding : Common ↪ List Bool :=
  encPair (encPair encUnary fieldPEncoding) (encList encBits)
def innerInputEncoding : InnerInput ↪ List Bool :=
  encPair commonEncoding (encPair encBool (encPair encBits (encPair pointWordsEncoding encBits)))

def prepareParams (p : Common × List Bool) : Params :=
  ((modulusBudget p.1.1.1, p.1.1.2), p.2)

theorem prepareParams_polytime :
    ComputableInPolyTime prepareParams (encPair commonEncoding encBits) paramsEncoding := by
  have h₀ : ComputableInPolyTime (fun p : Common × List Bool => p.1.1.1)
      (encPair commonEncoding encBits) encUnary := by
    unfold commonEncoding
    fun_prop
  have h₁ : ComputableInPolyTime (fun p : Common × List Bool => p.1.1.2)
      (encPair commonEncoding encBits) fieldPEncoding := by
    unfold commonEncoding
    fun_prop
  exact ((modulusBudget_polytime.comp h₀).prod h₁).prod (ComputableInPolyTime.snd _ _)

def innerTargetsOf (p : InnerInput) : List (List Bool) :=
  p.2.2.1 :: (if p.2.1 then p.1.2.take 3 else [])

theorem innerTargetsOf_polytime :
    ComputableInPolyTime innerTargetsOf innerInputEncoding (encList encBits) := by
  have h₀ : ComputableInPolyTime (fun p : InnerInput => p.2.2.1) innerInputEncoding encBits := by
    unfold innerInputEncoding
    fun_prop
  have h₁ : ComputableInPolyTime (fun p : InnerInput => p.2.1) innerInputEncoding encBool := by
    unfold innerInputEncoding
    fun_prop
  have h₂ : ComputableInPolyTime (fun p : InnerInput => p.1.2) innerInputEncoding
      (encList encBits) := by
    unfold innerInputEncoding commonEncoding
    fun_prop
  exact (ComputableInPolyTime.cons encBits).comp
    (h₀.prod (h₁.ite (ComputableInPolyTime.listTakeWithInput h₂ (.const 3)) (.const [])))

def innerTargetMoments (p : InnerInput) : List PointWords :=
  (innerTargetsOf p).map (fun t => nativeMoments ((p.1.1.2, t), innerDim p.1.1.1))

theorem innerTargetMoments_polytime :
    ComputableInPolyTime innerTargetMoments innerInputEncoding (encList pointWordsEncoding) := by
  unfold innerTargetMoments pointWordsEncoding
  apply ComputableInPolyTime.mapWithInput innerTargetsOf_polytime
  apply nativeMoments_polytime.comp
  have hn : ComputableInPolyTime (fun p : InnerInput × List Bool => p.1.1.1.1)
      (encPair innerInputEncoding encBits) encUnary := by
    unfold innerInputEncoding commonEncoding
    fun_prop
  have hf : ComputableInPolyTime (fun p : InnerInput × List Bool => p.1.1.1.2)
      (encPair innerInputEncoding encBits) fieldPEncoding := by
    unfold innerInputEncoding commonEncoding
    fun_prop
  exact (hf.prod (ComputableInPolyTime.snd _ _)).prod (innerDim_polytime.comp hn)

def innerNodeWords (p : InnerInput) : List (List Bool) :=
  p.1.2.take (if p.2.1 then 4 else 1)

theorem innerNodeWords_polytime :
    ComputableInPolyTime innerNodeWords innerInputEncoding (encList encBits) := by
  have h₀ : ComputableInPolyTime (fun p : InnerInput => p.1.2) innerInputEncoding
      (encList encBits) := by unfold innerInputEncoding commonEncoding; fun_prop
  have h₁ : ComputableInPolyTime (fun p : InnerInput => p.2.1) innerInputEncoding encBool := by
    unfold innerInputEncoding
    fun_prop
  exact ComputableInPolyTime.listTakeWithInput h₀ (h₁.ite (.const 4) (.const 1))

def innerCurveQuery (p : InnerInput) : VectorQuery :=
  (prepareParams (p.1, p.2.2.2.2), (innerNodeWords p).zip (innerTargetMoments p), p.2.2.2.1)

theorem innerCurveQuery_polytime :
    ComputableInPolyTime innerCurveQuery innerInputEncoding vectorQueryEncoding := by
  have hp : ComputableInPolyTime (fun p : InnerInput => (p.1, p.2.2.2.2))
      innerInputEncoding (encPair commonEncoding encBits) := by
    unfold innerInputEncoding
    fun_prop
  have hw : ComputableInPolyTime (fun p : InnerInput => p.2.2.2.1)
      innerInputEncoding pointWordsEncoding := by unfold innerInputEncoding; fun_prop
  have hx := (ComputableInPolyTime.zip encBits pointWordsEncoding).comp
    (innerNodeWords_polytime.prod innerTargetMoments_polytime)
  exact (prepareParams_polytime.comp hp).prod (hx.prod hw)

def nativeInnerCurvePoint : InnerInput → PointWords := nativeCurveVector ∘ innerCurveQuery

theorem nativeInnerCurvePoint_polytime :
    ComputableInPolyTime nativeInnerCurvePoint innerInputEncoding pointWordsEncoding :=
  ComputableInPolyTime.comp (f := nativeCurveVector) (g := innerCurveQuery)
    nativeCurveVector_polytime innerCurveQuery_polytime

abbrev OuterInput := Common × (List PointWords × (PointWords × List Bool))

def outerInputEncoding : OuterInput ↪ List Bool :=
  encPair commonEncoding (encPair (encList pointWordsEncoding) (encPair pointWordsEncoding encBits))

def outerCurveQuery (p : OuterInput) : VectorQuery :=
  (prepareParams (p.1, p.2.2.2), (p.1.2.take 3).zip p.2.1, p.2.2.1)

theorem outerCurveQuery_polytime :
    ComputableInPolyTime outerCurveQuery outerInputEncoding vectorQueryEncoding := by
  have h₀ : ComputableInPolyTime (fun p : OuterInput => p.1.2)
      outerInputEncoding (encList encBits) := by unfold outerInputEncoding commonEncoding; fun_prop
  have hp : ComputableInPolyTime (fun p : OuterInput => (p.1, p.2.2.2))
      outerInputEncoding (encPair commonEncoding encBits) := by unfold outerInputEncoding; fun_prop
  have hb : ComputableInPolyTime (fun p : OuterInput => p.2.1)
      outerInputEncoding (encList pointWordsEncoding) := by unfold outerInputEncoding; fun_prop
  have hw : ComputableInPolyTime (fun p : OuterInput => p.2.2.1)
      outerInputEncoding pointWordsEncoding := by unfold outerInputEncoding; fun_prop
  have hx := (ComputableInPolyTime.zip encBits pointWordsEncoding).comp
    ((ComputableInPolyTime.listTakeWithInput h₀ (.const 3)).prod hb)
  exact (prepareParams_polytime.comp hp).prod (hx.prod hw)

def nativeOuterCurvePoint : OuterInput → PointWords := nativeCurveVector ∘ outerCurveQuery

theorem nativeOuterCurvePoint_polytime :
    ComputableInPolyTime nativeOuterCurvePoint outerInputEncoding pointWordsEncoding :=
  ComputableInPolyTime.comp (f := nativeCurveVector) (g := outerCurveQuery)
    nativeCurveVector_polytime outerCurveQuery_polytime

end Papers.LowTotalDegree.ProjectionPCPFieldBitNativeCurvePreparation
