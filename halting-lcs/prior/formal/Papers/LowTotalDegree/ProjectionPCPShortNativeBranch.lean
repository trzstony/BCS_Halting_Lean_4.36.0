module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeMaskWords
public import Papers.LowTotalDegree.ProjectionPCPShortNativeRowCodec
import Mathlib.Tactic

/-! Enumerate the actual conditional mask and slot loops for all three
branches. Inputs are compact field draws or compact constraint occurrences
with their incoming positive ticket denominator. -/

@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPShortNativeBranch

open Turing.MultiTapeTM
open ProjectionPCPNativeTicketTable ProjectionPCPFieldBitNativeMaskWords
open ProjectionPCPShortNativeRowCodec

abbrev RepairInput := (ℕ × CoordinateWire) × ℕ
abbrev UniformInput := (ℕ × (Key × ℕ)) × ℕ

def repairInputEncoding : RepairInput ↪ List Bool :=
  encPair (encPair encUnary coordEncoding) encNat

def uniformInputEncoding : UniformInput ↪ List Bool :=
  encPair (encPair encUnary (encPair encBits encUnary)) encNat

def partnerWords (p : ℕ × List Bool) : List (List Bool) :=
  (maskWords (p.1, p.2.length)).filter (fun b => !(b == p.2))

def partnerInputEncoding : (ℕ × List Bool) ↪ List Bool := encPair encUnary encBits

theorem partnerWords_polytime :
    ComputableInPolyTime partnerWords partnerInputEncoding (encList encBits) := by
  have hM : ComputableInPolyTime (fun p : ℕ × List Bool => (p.1, p.2.length))
      partnerInputEncoding (encPair encUnary encUnary) := by
    unfold partnerInputEncoding
    fun_prop
  apply ComputableInPolyTime.filterWithInput (maskWords_polytime.comp hM)
  apply ComputableInPolyTime.bool_not.comp
  unfold partnerInputEncoding
  fun_prop

theorem partnerWords_mem (p : ℕ × List Bool)
    (h : 2 ^ p.2.length ≤ Papers.LowTotalDegree.Tuple.nativeLayoutFieldBudget (maskBudget p.1))
    (w : List Bool) :
    w ∈ partnerWords p ↔
      w.length = p.2.length ∧ w ≠ List.replicate p.2.length false ∧ w ≠ p.2 := by
  unfold partnerWords
  rw [List.mem_filter, maskWords_mem (p.1, p.2.length) h w]
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne, and_assoc]

theorem partnerWords_nodup (p : ℕ × List Bool) : (partnerWords p).Nodup :=
  (maskWords_nodup _).filter _

def partners (p : RepairInput) : List (List Bool) :=
  partnerWords (p.1.1, p.1.2.2)

theorem partners_polytime :
    ComputableInPolyTime partners repairInputEncoding (encList encBits) := by
  apply partnerWords_polytime.comp
  unfold repairInputEncoding partnerInputEncoding coordEncoding
  fun_prop

def repairDenominator (p : RepairInput) : ℕ := p.2 * 3 * (partners p).length * 3

theorem repairDenominator_polytime :
    ComputableInPolyTime repairDenominator repairInputEncoding encNat := by
  have hn := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list encBits).comp partners_polytime)
  have hd : ComputableInPolyTime (fun p : RepairInput => p.2) repairInputEncoding encNat :=
    ComputableInPolyTime.snd _ _
  exact ComputableInPolyTime.binary_mul'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.binary_mul' hd (.const 3)) hn)
    (.const 3)

def emitRepair (p : RepairInput) : Tickets :=
  (partners p).flatMap (fun t =>
    emitRow (tripleRow (1, p.1.2.1, p.1.2.2, t), repairDenominator p))

theorem emitRepair_polytime :
    ComputableInPolyTime emitRepair repairInputEncoding ticketsEncoding := by
  unfold emitRepair
  apply ComputableInPolyTime.flatMapWithInput partners_polytime
  apply emitRow_polytime.comp
  have hp : ComputableInPolyTime (fun p : RepairInput × List Bool =>
      ((1 : Fin 3), p.1.1.2.1, p.1.1.2.2, p.2))
      (encPair repairInputEncoding encBits) tripleInputEncoding := by
    unfold repairInputEncoding tripleInputEncoding coordEncoding
    fun_prop
  exact (tripleRow_polytime.comp hp).prod
    (repairDenominator_polytime.comp (ComputableInPolyTime.fst _ _))

def endpointMasks (p : UniformInput) : List (List Bool) :=
  maskWords (p.1.1, p.1.2.2)

theorem endpointMasks_polytime :
    ComputableInPolyTime endpointMasks uniformInputEncoding (encList encBits) := by
  apply maskWords_polytime.comp
  unfold uniformInputEncoding
  fun_prop

def uniformDenominator (p : UniformInput) : ℕ :=
  p.2 * 3 * 2 * ((endpointMasks p).length * ((endpointMasks p).length - 1)) * 3

theorem uniformDenominator_polytime :
    ComputableInPolyTime uniformDenominator uniformInputEncoding encNat := by
  have hn := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list encBits).comp endpointMasks_polytime)
  have hd : ComputableInPolyTime (fun p : UniformInput => p.2) uniformInputEncoding encNat :=
    ComputableInPolyTime.snd _ _
  have hm := ComputableInPolyTime.binary_mul' hn (ComputableInPolyTime.binary_sub' hn (.const 1))
  exact ComputableInPolyTime.binary_mul'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.binary_mul'
      (ComputableInPolyTime.binary_mul' hd (.const 3)) (.const 2)) hm) (.const 3)

def otherMasks (p : UniformInput × List Bool) : List (List Bool) :=
  (endpointMasks p.1).filter (fun b => !(b == p.2))

theorem otherMasks_polytime :
    ComputableInPolyTime otherMasks (encPair uniformInputEncoding encBits) (encList encBits) := by
  apply ComputableInPolyTime.filterWithInput
    (endpointMasks_polytime.comp (ComputableInPolyTime.fst _ _))
  apply ComputableInPolyTime.bool_not.comp
  fun_prop

def emitUniformPair (p : UniformInput × List Bool) : Tickets :=
  (otherMasks p).flatMap (fun t =>
    emitRow (tripleRow (0, p.1.1.2.1, p.2, t), uniformDenominator p.1))

theorem emitUniformPair_polytime :
    ComputableInPolyTime emitUniformPair (encPair uniformInputEncoding encBits)
      ticketsEncoding := by
  unfold emitUniformPair
  apply ComputableInPolyTime.flatMapWithInput otherMasks_polytime
  apply emitRow_polytime.comp
  have hp : ComputableInPolyTime (fun p : (UniformInput × List Bool) × List Bool =>
      ((0 : Fin 3), p.1.1.1.2.1, p.1.2, p.2))
      (encPair (encPair uniformInputEncoding encBits) encBits) tripleInputEncoding := by
    unfold uniformInputEncoding tripleInputEncoding
    fun_prop
  exact (tripleRow_polytime.comp hp).prod (uniformDenominator_polytime.comp
    ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))

def emitUniform (p : UniformInput) : Tickets :=
  (endpointMasks p).flatMap (fun a => emitUniformPair (p, a))

theorem emitUniform_polytime :
    ComputableInPolyTime emitUniform uniformInputEncoding ticketsEncoding :=
  ComputableInPolyTime.flatMapWithInput endpointMasks_polytime emitUniformPair_polytime

def testedDenominator (p : RowWire × ℕ) : ℕ := p.2 * p.1.2.2.length * 3

theorem testedDenominator_polytime :
    ComputableInPolyTime testedDenominator (encPair rowWireEncoding encNat) encNat := by
  have hp : ComputableInPolyTime (fun p : RowWire × ℕ => p.1.2.2)
      (encPair rowWireEncoding encNat) (encList coordEncoding) := by
    unfold rowWireEncoding
    fun_prop
  have hn := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list coordEncoding).comp hp)
  exact ComputableInPolyTime.binary_mul'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.snd _ _) hn) (.const 3)

def emitTested (p : RowWire × ℕ) : Tickets := emitRow (p.1, testedDenominator p)

theorem emitTested_polytime :
    ComputableInPolyTime emitTested (encPair rowWireEncoding encNat) ticketsEncoding :=
  emitRow_polytime.comp ((ComputableInPolyTime.fst _ _).prod testedDenominator_polytime)

end Papers.LowTotalDegree.ProjectionPCPShortNativeBranch
