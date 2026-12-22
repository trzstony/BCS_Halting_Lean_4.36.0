module

public import Papers.LowTotalDegree.TupleNativeGateIdentity
public import Papers.LowTotalDegree.TupleNativeWireLineCheck
import Mathlib.Tactic

/-! Native evaluation of both sides of the verifier's exact factored field
identity on a supplied, serialized circuit. Circuit generation is separate. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing.MultiTapeTM

/-- Three wire indices in the original order and eight local acceptance bits. -/
abbrev NativeIdentityGate := List ℕ × List Bool

def nativeIdentityGateEncoding : NativeIdentityGate ↪ List Bool :=
  encPair (encList encUnary) encBits

/-- Output index, five literal indices in order, and all gates in order. -/
abbrev NativeIdentityCircuit := (ℕ × List ℕ) × List NativeIdentityGate

def nativeIdentityCircuitEncoding : NativeIdentityCircuit ↪ List Bool :=
  encPair (encPair encUnary (encList encUnary)) (encList nativeIdentityGateEncoding)

/-- Modulus/width, supplied circuit, checked point, and Bob's complete reply. -/
abbrev NativeIdentityInput :=
  NativeFieldParams × (NativeIdentityCircuit × (List (List Bool) × List (List Bool)))

def nativeIdentityEncoding : NativeIdentityInput ↪ List Bool :=
  encPair nativeFieldParamsEncoding
    (encPair nativeIdentityCircuitEncoding (encPair (encList encBits) (encList encBits)))

def nativeIdentityGateInput (p : NativeIdentityInput) (g : NativeIdentityGate) : NativeGateInput :=
  (p.1,g.2,(List.range 3).map (fun k => p.2.2.1.getD (g.1.getD k 0) []))

theorem nativeIdentityGateInput_polytime :
    ComputableInPolyTime (fun p : NativeIdentityInput × NativeIdentityGate =>
      nativeIdentityGateInput p.1 p.2) (encPair nativeIdentityEncoding nativeIdentityGateEncoding)
      nativeGateEncoding := by
  let enc := encPair nativeIdentityEncoding nativeIdentityGateEncoding
  have hpt : ComputableInPolyTime (fun p : NativeIdentityInput × NativeIdentityGate => p.1.1)
      enc nativeFieldParamsEncoding := by unfold enc nativeIdentityEncoding; fun_prop
  have ht : ComputableInPolyTime (fun p : NativeIdentityInput × NativeIdentityGate => p.2.2)
      enc encBits := by unfold enc nativeIdentityGateEncoding; fun_prop
  have hx : ComputableInPolyTime (fun p : (NativeIdentityInput × NativeIdentityGate) × ℕ =>
      p.1.1.2.2.1.getD (p.1.2.1.getD p.2 0) []) (encPair enc encUnary) encBits := by
    unfold enc nativeIdentityEncoding nativeIdentityGateEncoding
    fun_prop
  have hcoords := ComputableInPolyTime.mapWithInput
    (f := fun (p : NativeIdentityInput × NativeIdentityGate) k =>
      p.1.2.2.1.getD (p.2.1.getD k 0) [])
    (ComputableInPolyTime.const (List.range 3)) hx
  exact hpt.prod (ht.prod hcoords)

def nativeIdentityLiteralTerm (p : NativeIdentityInput) (i : ℕ) : List Bool :=
  nativeResidueAddition (p.2.2.2.getD i [],p.2.2.1.getD (p.2.1.1.2.getD i 0) [])

theorem nativeIdentityLiteralTerm_polytime :
    ComputableInPolyTime (fun p : NativeIdentityInput × ℕ => nativeIdentityLiteralTerm p.1 p.2)
      (encPair nativeIdentityEncoding encUnary) encBits := by
  let enc := encPair nativeIdentityEncoding encUnary
  have ha : ComputableInPolyTime (fun p : NativeIdentityInput × ℕ => p.1.2.2.2.getD p.2 [])
      enc encBits := by unfold enc nativeIdentityEncoding; fun_prop
  have hz : ComputableInPolyTime
      (fun p : NativeIdentityInput × ℕ => p.1.2.2.1.getD (p.1.2.1.1.2.getD p.2 0) [])
      enc encBits := by unfold enc nativeIdentityEncoding nativeIdentityCircuitEncoding; fun_prop
  exact ComputableInPolyTime.bitsZipWithInput Bool.xor ha hz

def nativeIdentityRightTerm (p : NativeIdentityInput) (i : ℕ) : List Bool :=
  let x := p.2.2.1.getD i []
  nativeBinaryFieldMul (p.1.2,
    nativeBinaryFieldMul (p.1.2,p.2.2.2.getD (5 + i) [],x),
    nativeResidueAddition (nativeBinaryOne p.1.1,x))

theorem nativeIdentityRightTerm_polytime :
    ComputableInPolyTime (fun p : NativeIdentityInput × ℕ => nativeIdentityRightTerm p.1 p.2)
      (encPair nativeIdentityEncoding encUnary) encBits := by
  let enc := encPair nativeIdentityEncoding encUnary
  have hm : ComputableInPolyTime (fun p : NativeIdentityInput × ℕ => p.1.1.2)
      enc encBits := by unfold enc nativeIdentityEncoding nativeFieldParamsEncoding; fun_prop
  have he : ComputableInPolyTime (fun p : NativeIdentityInput × ℕ => p.1.1.1)
      enc encUnary := by unfold enc nativeIdentityEncoding nativeFieldParamsEncoding; fun_prop
  have hanswer : ComputableInPolyTime
      (fun p : NativeIdentityInput × ℕ => p.1.2.2.2.getD (5+p.2) [])
      enc encBits := by unfold enc nativeIdentityEncoding; fun_prop
  have hx : ComputableInPolyTime (fun p : NativeIdentityInput × ℕ => p.1.2.2.1.getD p.2 [])
      enc encBits := by unfold enc nativeIdentityEncoding; fun_prop
  have hm₁ := nativeBinaryFieldMul_polytime.comp (hm.prod (hanswer.prod hx))
  have hneg := ComputableInPolyTime.bitsZipWithInput Bool.xor (nativeBinaryOne_polytime.comp he) hx
  exact nativeBinaryFieldMul_polytime.comp (hm.prod (hm₁.prod hneg))

def nativeIdentityGateProduct (p : NativeIdentityInput) : List Bool :=
  nativeFieldFold ((true,p.1),
    p.2.1.2.map (fun g => nativeGateIdentity (nativeIdentityGateInput p g)))

def nativeIdentityLiteralProduct (p : NativeIdentityInput) : List Bool :=
  nativeFieldFold ((true,p.1),(List.range 5).map (nativeIdentityLiteralTerm p))

def nativeIdentityLeft (p : NativeIdentityInput) : List Bool :=
  nativeBinaryFieldMul (p.1.2,
    nativeBinaryFieldMul (p.1.2,p.2.2.1.getD p.2.1.1.1 [],nativeIdentityGateProduct p),
    nativeIdentityLiteralProduct p)

def nativeIdentityRight (p : NativeIdentityInput) : List Bool :=
  nativeFieldFold ((false,p.1),(List.range p.2.2.1.length).map (nativeIdentityRightTerm p))

private theorem nativeIdentityFoldContext_polytime (b : Bool) :
    ComputableInPolyTime (fun p : NativeIdentityInput => (b,p.1))
      nativeIdentityEncoding nativeFieldFoldContextEncoding := by
  unfold nativeIdentityEncoding nativeFieldFoldContextEncoding
  fun_prop

theorem nativeIdentityGateProduct_polytime :
    ComputableInPolyTime nativeIdentityGateProduct nativeIdentityEncoding encBits := by
  have hg : ComputableInPolyTime (fun p : NativeIdentityInput => p.2.1.2)
      nativeIdentityEncoding (encList nativeIdentityGateEncoding) := by
    unfold nativeIdentityEncoding nativeIdentityCircuitEncoding
    fun_prop
  have hvalues := ComputableInPolyTime.mapWithInput
    (f := fun p g => nativeGateIdentity (nativeIdentityGateInput p g)) hg
    (nativeGateIdentity_polytime.comp nativeIdentityGateInput_polytime)
  exact nativeFieldFold_polytime.comp ((nativeIdentityFoldContext_polytime true).prod hvalues)

theorem nativeIdentityLiteralProduct_polytime :
    ComputableInPolyTime nativeIdentityLiteralProduct nativeIdentityEncoding encBits := by
  have hvalues := ComputableInPolyTime.mapWithInput (ComputableInPolyTime.const (List.range 5))
    nativeIdentityLiteralTerm_polytime
  exact nativeFieldFold_polytime.comp ((nativeIdentityFoldContext_polytime true).prod hvalues)

theorem nativeIdentityLeft_polytime :
    ComputableInPolyTime nativeIdentityLeft nativeIdentityEncoding encBits := by
  have hm : ComputableInPolyTime (fun p : NativeIdentityInput => p.1.2)
      nativeIdentityEncoding encBits := by
    unfold nativeIdentityEncoding nativeFieldParamsEncoding
    fun_prop
  have hx : ComputableInPolyTime (fun p : NativeIdentityInput => p.2.2.1.getD p.2.1.1.1 [])
      nativeIdentityEncoding encBits := by
    unfold nativeIdentityEncoding nativeIdentityCircuitEncoding
    fun_prop
  have hp := nativeBinaryFieldMul_polytime.comp
    (hm.prod (hx.prod nativeIdentityGateProduct_polytime))
  exact nativeBinaryFieldMul_polytime.comp (hm.prod (hp.prod nativeIdentityLiteralProduct_polytime))

theorem nativeIdentityRight_polytime :
    ComputableInPolyTime nativeIdentityRight nativeIdentityEncoding encBits := by
  have hi : ComputableInPolyTime (fun p : NativeIdentityInput => List.range p.2.2.1.length)
      nativeIdentityEncoding (encList encUnary) := by unfold nativeIdentityEncoding; fun_prop
  exact nativeFieldFold_polytime.comp ((nativeIdentityFoldContext_polytime false).prod
    (ComputableInPolyTime.mapWithInput hi nativeIdentityRightTerm_polytime))

def nativeIdentityCheck (p : NativeIdentityInput) : Bool :=
  nativeIdentityLeft p == nativeIdentityRight p

theorem nativeIdentityCheck_polytime :
    ComputableInPolyTime nativeIdentityCheck nativeIdentityEncoding encBool :=
  nativeIdentityLeft_polytime.beq nativeIdentityRight_polytime

end Papers.LowTotalDegree.Tuple
