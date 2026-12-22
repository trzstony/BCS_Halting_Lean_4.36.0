module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeMaskExact
public import Papers.LowTotalDegree.ProjectionPCPShortNativeVisibleCodec
import Mathlib.Tactic

/-! Uniform and repair rows use the exact ordered nonzero pairs, and emit
one ticket per slot with the precise denominator of the sampled law. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPShortNativeBranchExact

open Finset Papers.LowTotalDegree.Tuple BCSHalting.RecoveryPuncturedDesign
open ProjectionPCPFieldBitDraw ProjectionPCPShortVerifier ProjectionPCPShortTables
open ProjectionPCPFieldBitNativeCoordinateCodec ProjectionPCPFieldBitNativeMaskExact
open ProjectionPCPFieldBitNativeMaskCodec ProjectionPCPFieldBitNativeFieldLabel
open ProjectionPCPFieldBitNativeMaskWords ProjectionPCPShortOccurrence
open ProjectionPCPShortNativeBranch ProjectionPCPShortNativeRowCodec
open ProjectionPCPShortNativeSlots ProjectionPCPShortNativeVisibleCodec
open ProjectionPCPNativeTicketTable

local notation "Bit" => ZMod 2

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m ℓ s k : ℕ}

local notation "Names" => Name F m ℓ s
local notation "Widths" => (Width k : Names → Type)
local notation "Question" => AliceQuestion Widths

def code (key : Names → Key) (c : Coordinate Widths) : CoordinateWire :=
  (key c.1, maskWire c.1 c.2.val)

def rawTicket (key : Names → Key) (q : Question) (c : Coordinate Widths) (d : ℕ) : Ticket :=
  (visibleKey (rowWireEncoding (rowWire (code key) q), coordEncoding (code key c),
    List.ofFn (fun a => nativeFieldBit (projectedBit q c a))), d)

theorem emitRow_exact (key : Names → Key) (q : Question) (d : ℕ) :
    emitRow (rowWire (code key) q, d) =
      List.ofFn (fun i => rawTicket key q (q.position i) d) := by
  unfold emitRow packed
  change rowTickets ((ProjectionPCPShortNativeRead.kindWire q,
    rowWireEncoding (rowWire (code key) q),
    (List.ofFn (fun i => code key (q.position i))).map coordEncoding), d) = _
  rw [List.map_ofFn]
  exact rowTickets_exact q (rowWireEncoding (rowWire (code key) q))
    (fun c => coordEncoding (code key c)) d

private theorem nativeFieldBit_add (a b : Bit) :
    nativeFieldBit (a + b) = Bool.xor (nativeFieldBit a) (nativeFieldBit b) := by
  fin_cases a <;> fin_cases b <;> decide

private theorem zip_ofFn {α β γ : Type} (f : α → β → γ) {n : ℕ}
    (a : Fin n → α) (b : Fin n → β) :
    (List.ofFn a).zipWith f (List.ofFn b) = List.ofFn (fun i => f (a i) (b i)) := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp only [List.getElem_zipWith, List.getElem_ofFn]

theorem maskWire_add (i : Names) (a b : Widths i → Bit) :
    (maskWire i a).zipWith Bool.xor (maskWire i b) = maskWire i (a + b) := by
  cases i with
  | inl i =>
    unfold maskWire packedMask
    rw [zip_ofFn]
    congr 1
    funext j
    exact (nativeFieldBit_add _ _).symm
  | inr i =>
    unfold maskWire
    rw [zip_ofFn]
    congr 1
    funext j
    exact (nativeFieldBit_add _ _).symm

theorem tripleRow_uniform (key : Names → Key) (i : Names) (p : OrderedPair (Widths i) Bit) :
    tripleRow (0, key i, maskWire i p.val.1.val, maskWire i p.val.2.val) =
      rowWire (code key) (.uniform i p) := by
  simp only [tripleRow, rowWire, maskWire_add]
  rfl

theorem tripleRow_repair (key : Names → Key) (i : Names) (p : OrderedPair (Widths i) Bit) :
    tripleRow (1, key i, maskWire i p.val.1.val, maskWire i p.val.2.val) =
      rowWire (code key) (.repair i p) := by
  simp only [tripleRow, rowWire, maskWire_add]
  rfl

theorem partner_card {J : Type} [Fintype J] [DecidableEq J] (r : Point J Bit) :
    Fintype.card (Partner r) = Fintype.card (Point J Bit) - 1 := by
  let S : Finset (Point J Bit) := univ.erase r
  rw [Fintype.card_of_subtype S (show ∀ t, t ∈ S ↔ t ≠ r from fun t => by simp [S])]
  exact (card_erase_of_mem (mem_univ r)).trans (by rw [card_univ])

def orderedEquiv {J : Type} : ((r : Point J Bit) × Partner r) ≃ OrderedPair J Bit where
  toFun p := chosenPair p.1 p.2
  invFun p := ⟨p.val.1, ⟨p.val.2, p.property.symm⟩⟩
  left_inv p := by cases p; rfl
  right_inv p := by cases p; rfl

theorem ordered_card {J : Type} [Fintype J] [DecidableEq J] :
    Fintype.card (OrderedPair J Bit) =
      Fintype.card (Point J Bit) * (Fintype.card (Point J Bit) - 1) := by
  rw [← Fintype.card_congr (orderedEquiv (J := J)), Fintype.card_sigma]
  simp

def uniformAt (key : Names → Key) (i : Names) (d : ℕ) :
    OrderedPair (Widths i) Bit → Tickets := fun p =>
  List.ofFn (fun j => rawTicket key (.uniform i p) ⟨i, entry p j⟩
    (d * 3 * 2 * Fintype.card (OrderedPair (Widths i) Bit) * 3))

def repairAt (key : Names → Key) (i : Names) (r : Point (Widths i) Bit) (d : ℕ) :
    Partner r → Tickets := fun t =>
  List.ofFn (fun j => rawTicket key (.repair i (chosenPair r t)) ⟨i, entry (chosenPair r t) j⟩
    (d * 3 * Fintype.card (Partner r) * 3))

theorem emitRepair_perm (key : Names → Key) (i : Names) (r : Point (Widths i) Bit)
    (n d : ℕ) (h : 2 ^ Fintype.card (Widths i) ≤ nativeLayoutFieldBudget (maskBudget n)) :
    (emitRepair ((n, code key ⟨i, r⟩), d)).Perm
      ((Finset.univ : Finset (Partner r)).toList.flatMap (repairAt key i r d)) := by
  unfold emitRepair
  change ((partnerWords (n, maskWire i r.val)).flatMap _).Perm _
  refine ((partnerWords_perm n i r h).flatMap_right _).trans ?_
  rw [List.flatMap_map]
  apply List.Perm.of_eq
  apply List.flatMap_congr
  intro t _
  have hd : repairDenominator ((n, code key ⟨i, r⟩), d) =
      d * 3 * Fintype.card (Partner r) * 3 := by
    unfold repairDenominator partners
    change d * 3 * (partnerWords (n, maskWire i r.val)).length * 3 = _
    rw [partnerWords_length n i r h]
  change emitRow (tripleRow (1, key i, maskWire i r.val, maskWire i t.val.val), _) = _
  rw [hd, show tripleRow (1, key i, maskWire i r.val, maskWire i t.val.val) =
    rowWire (code key) (.repair i (chosenPair r t)) from tripleRow_repair key i (chosenPair r t),
    emitRow_exact]
  rfl

theorem emitUniform_perm (key : Names → Key) (i : Names) (n d : ℕ)
    (h : 2 ^ Fintype.card (Widths i) ≤ nativeLayoutFieldBudget (maskBudget n)) :
    (emitUniform ((n, key i, Fintype.card (Widths i)), d)).Perm
      ((Finset.univ : Finset (Point (Widths i) Bit)).toList.flatMap (fun r =>
        (Finset.univ : Finset (Partner r)).toList.flatMap
          (fun t => uniformAt key i d (chosenPair r t)))) := by
  unfold emitUniform endpointMasks
  refine ((maskWords_perm n i h).flatMap_right _).trans ?_
  rw [List.flatMap_map]
  apply List.Perm.flatMap_left
  intro r _
  unfold emitUniformPair otherMasks endpointMasks
  rw [← maskWire_length i r.val]
  refine ((partnerWords_perm n i r h).flatMap_right _).trans ?_
  rw [List.flatMap_map]
  apply List.Perm.of_eq
  apply List.flatMap_congr
  intro t _
  have hd : uniformDenominator ((n, key i, Fintype.card (Widths i)), d) =
      d * 3 * 2 * Fintype.card (OrderedPair (Widths i) Bit) * 3 := by
    rw [ordered_card]
    unfold uniformDenominator endpointMasks
    change d * 3 * 2 * ((maskWords (n, Fintype.card (Widths i))).length *
      ((maskWords (n, Fintype.card (Widths i))).length - 1)) * 3 = _
    rw [maskWords_length n i h]
  rw [maskWire_length i r.val]
  change emitRow (tripleRow (0, key i, maskWire i r.val, maskWire i t.val.val), _) = _
  rw [hd, show tripleRow (0, key i, maskWire i r.val, maskWire i t.val.val) =
    rowWire (code key) (.uniform i (chosenPair r t)) from tripleRow_uniform key i (chosenPair r t),
    emitRow_exact]
  rfl

end Papers.LowTotalDegree.ProjectionPCPShortNativeBranchExact
