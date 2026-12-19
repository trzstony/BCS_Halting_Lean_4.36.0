module

public import Papers.LowTotalDegree.TupleNativeMIPREGates
import Mathlib.Tactic

/-! Native parser for the original binary Cook–Levin gate packet. Each reference is capped
before being materialized in unary; only a public sized, valid descriptor is interpreted
literally. The five original tags become the six native operations (one per Boolean
constant). -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing.MultiTapeTM

def nativeSourceRefRead (op : ℕ) (p : ℕ × List Bool) : Option NativeRawClauseGate :=
  (nativeSourceNatRead p).map (fun i => (op,i,0))

private theorem nativeSourceRefRead_polytime (op : ℕ) :
    ComputableInPolyTime (nativeSourceRefRead op) (encPair encUnary encBits)
      (encOption nativeRawClauseGateEncoding) := by
  unfold nativeSourceRefRead nativeRawClauseGateEncoding
  exact nativeSourceNatRead_polytime.optionMapWithInput (by fun_prop)

def nativeSourceRefsRead (op : ℕ) (p : ℕ × (List Bool × List Bool)) :
    Option NativeRawClauseGate :=
  (nativeSourceNatRead (p.1,p.2.1)).elim none fun i =>
    (nativeSourceNatRead (p.1,p.2.2)).map (fun j => (op,i,j))

private theorem nativeSourceRefsRead_polytime (op : ℕ) :
    ComputableInPolyTime (nativeSourceRefsRead op) (encPair encUnary (encPair encBits encBits))
      (encOption nativeRawClauseGateEncoding) := by
  let enc := encPair encUnary (encPair encBits encBits)
  have h₁ : ComputableInPolyTime (fun p : ℕ × (List Bool × List Bool) => (p.1,p.2.1))
      enc (encPair encUnary encBits) := by unfold enc; fun_prop
  have h₂ : ComputableInPolyTime (fun p : (ℕ × (List Bool × List Bool)) × ℕ =>
      (p.1.1,p.1.2.2)) (encPair enc encUnary) (encPair encUnary encBits) := by
    unfold enc
    fun_prop
  have hval : ComputableInPolyTime
      (fun p : ((ℕ × (List Bool × List Bool)) × ℕ) × ℕ => (op,p.1.2,p.2))
      (encPair (encPair enc encUnary) encUnary) nativeRawClauseGateEncoding := by
    unfold nativeRawClauseGateEncoding
    fun_prop
  exact (nativeSourceNatRead_polytime.comp h₁).optionElimWithInput (.const none)
    ((nativeSourceNatRead_polytime.comp h₂).optionMapWithInput hval)

def nativeSourceBinaryGateRead (op : ℕ) (p : ℕ × List Bool) : Option NativeRawClauseGate :=
  (nativeSourceTreePair p.2).elim none (fun q => nativeSourceRefsRead op (p.1,q))

private theorem nativeSourceBinaryGateRead_polytime (op : ℕ) :
    ComputableInPolyTime (nativeSourceBinaryGateRead op) (encPair encUnary encBits)
      (encOption nativeRawClauseGateEncoding) := by
  unfold nativeSourceBinaryGateRead
  exact (nativeSourceTreePair_polytime.comp (.snd encUnary encBits)).optionElimWithInput
    (.const none) ((nativeSourceRefsRead_polytime op).comp (by fun_prop))

def nativeSourceGateBody (p : ℕ × (List Bool × List Bool)) : Option NativeRawClauseGate :=
  let cap := p.1
  let tag := p.2.1
  let b := p.2.2
  if tag = (MIPRE.Cost.Data.ofNat 0).toBits then nativeSourceRefRead 0 (cap,b)
  else if tag = (MIPRE.Cost.Data.ofNat 1).toBits then
    if b = (MIPRE.Cost.Data.ofBool false).toBits then some (1,0,0)
    else if b = (MIPRE.Cost.Data.ofBool true).toBits then some (2,0,0)
    else none
  else if tag = (MIPRE.Cost.Data.ofNat 2).toBits then nativeSourceBinaryGateRead 3 (cap,b)
  else if tag = (MIPRE.Cost.Data.ofNat 3).toBits then nativeSourceBinaryGateRead 4 (cap,b)
  else if tag = (MIPRE.Cost.Data.ofNat 4).toBits then nativeSourceRefRead 5 (cap,b)
  else none

private theorem nativeSourceGateBody_polytime :
    ComputableInPolyTime nativeSourceGateBody (encPair encUnary (encPair encBits encBits))
      (encOption nativeRawClauseGateEncoding) := by
  let enc := encPair encUnary (encPair encBits encBits)
  have htag : ComputableInPolyTime (fun p : ℕ × (List Bool × List Bool) => p.2.1)
      enc encBits := by unfold enc; fun_prop
  have hb : ComputableInPolyTime (fun p : ℕ × (List Bool × List Bool) => p.2.2)
      enc encBits := by unfold enc; fun_prop
  have harg : ComputableInPolyTime (fun p : ℕ × (List Bool × List Bool) => (p.1,p.2.2))
      enc (encPair encUnary encBits) := by unfold enc; fun_prop
  have tag (n : ℕ) := htag.beq (.const (MIPRE.Cost.Data.ofNat n).toBits)
  have payload (b : Bool) := hb.beq (.const (MIPRE.Cost.Data.ofBool b).toBits)
  have h := (tag 0).ite ((nativeSourceRefRead_polytime 0).comp harg)
    ((tag 1).ite
      ((payload false).ite (.const (some (1,0,0)))
        ((payload true).ite (.const (some (2,0,0))) (.const none)))
      ((tag 2).ite ((nativeSourceBinaryGateRead_polytime 3).comp harg)
        ((tag 3).ite ((nativeSourceBinaryGateRead_polytime 4).comp harg)
          ((tag 4).ite ((nativeSourceRefRead_polytime 5).comp harg) (.const none)))))
  unfold nativeSourceGateBody
  simpa only [beq_iff_eq, Function.comp_apply] using h

def nativeSourceGateRead (p : ℕ × List Bool) : Option NativeRawClauseGate :=
  (nativeSourceTreePair p.2).elim none (fun q => nativeSourceGateBody (p.1,q))

theorem nativeSourceGateRead_polytime :
    ComputableInPolyTime nativeSourceGateRead (encPair encUnary encBits)
      (encOption nativeRawClauseGateEncoding) := by
  unfold nativeSourceGateRead
  exact (nativeSourceTreePair_polytime.comp (.snd encUnary encBits)).optionElimWithInput
    (.const none) (nativeSourceGateBody_polytime.comp (by fun_prop))

def mipreCappedGate (cap : ℕ) : MIPRE.SAT.Gate → NativeRawClauseGate
  | .input i => (0,min cap i,0)
  | .const false => (1,0,0)
  | .const true => (2,0,0)
  | .and i j => (3,min cap i,min cap j)
  | .or i j => (4,min cap i,min cap j)
  | .not i => (5,min cap i,0)

set_option maxRecDepth 500 in
theorem nativeSourceGateRead_mipre (cap : ℕ) (g : MIPRE.SAT.Gate) :
    nativeSourceGateRead (cap,g.toData.toBits) = some (mipreCappedGate cap g) := by
  cases g with
  | input i =>
      simp only [MIPRE.SAT.Gate.toData, nativeSourceGateRead, nativeSourceTreePair_mipre,
        Option.elim_some, nativeSourceGateBody, ite_true, nativeSourceRefRead,
        nativeSourceNatRead_mipre, Option.map_some, mipreCappedGate]
  | const b =>
      cases b <;> simp only [MIPRE.SAT.Gate.toData, nativeSourceGateRead,
        nativeSourceTreePair_mipre, Option.elim_some, mipreCappedGate, nativeSourceGateBody] <;>
        rfl
  | and i j =>
      simp only [MIPRE.SAT.Gate.toData, nativeSourceGateRead, nativeSourceTreePair_mipre,
        Option.elim_some, mipreCappedGate, nativeSourceGateBody]
      change nativeSourceBinaryGateRead 3 (cap,(MIPRE.Cost.encode (i,j)).toBits) = _
      simp only [nativeSourceBinaryGateRead, MIPRE.Cost.encode_prod, nativeSourceTreePair_mipre,
        Option.elim_some, nativeSourceRefsRead, nativeSourceNatRead_mipre, Option.map_some]
  | or i j =>
      simp only [MIPRE.SAT.Gate.toData, nativeSourceGateRead, nativeSourceTreePair_mipre,
        Option.elim_some, mipreCappedGate, nativeSourceGateBody]
      change nativeSourceBinaryGateRead 4 (cap,(MIPRE.Cost.encode (i,j)).toBits) = _
      simp only [nativeSourceBinaryGateRead, MIPRE.Cost.encode_prod, nativeSourceTreePair_mipre,
        Option.elim_some, nativeSourceRefsRead, nativeSourceNatRead_mipre, Option.map_some]
  | not i =>
      simp only [MIPRE.SAT.Gate.toData, nativeSourceGateRead, nativeSourceTreePair_mipre,
        Option.elim_some, mipreCappedGate, nativeSourceGateBody]
      change nativeSourceRefRead 5 (cap,(MIPRE.Cost.encode i).toBits) = _
      simp only [nativeSourceRefRead, nativeSourceNatRead_mipre, Option.map_some]

theorem mipreCappedGate_eq (cap : ℕ) (g : MIPRE.SAT.Gate)
    (hinput : ∀ i, g = .input i → i ≤ cap) (hrefs : ∀ i ∈ g.refs, i ≤ cap) :
    mipreCappedGate cap g = nativeRawClauseGateCode (mipreRawGate g) := by
  cases g with
  | input i => simp [mipreCappedGate, nativeRawClauseGateCode, mipreRawGate,
      Nat.min_eq_right (hinput i rfl)]
  | const b => cases b <;> rfl
  | and i j =>
      have hi := hrefs i (by simp [MIPRE.SAT.Gate.refs])
      have hj := hrefs j (by simp [MIPRE.SAT.Gate.refs])
      simp [mipreCappedGate, nativeRawClauseGateCode, mipreRawGate, hi, hj]
  | or i j =>
      have hi := hrefs i (by simp [MIPRE.SAT.Gate.refs])
      have hj := hrefs j (by simp [MIPRE.SAT.Gate.refs])
      simp [mipreCappedGate, nativeRawClauseGateCode, mipreRawGate, hi, hj]
  | not i =>
      have hi := hrefs i (by simp [MIPRE.SAT.Gate.refs])
      simp [mipreCappedGate, nativeRawClauseGateCode, mipreRawGate, hi]

end Papers.LowTotalDegree.Tuple
