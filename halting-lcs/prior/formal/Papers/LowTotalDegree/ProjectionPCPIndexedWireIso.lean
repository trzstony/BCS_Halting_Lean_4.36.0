module

public import Papers.LowTotalDegree.ProjectionPCPIndexedWire
import Mathlib.Tactic

/-! Exact transport from the raw packet table to the binary-indexed
table. The proof preserves first-match lookup even before checking
whether a row has positive mass. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPIndexedWireIso

open Finset QuantumParallelRepetition ProjectionPCPSupportGameIso
open ProjectionPCPNativeRelabel ProjectionPCPNativeTableUnpack ProjectionPCPNativeTicketTable
open ProjectionPCPTableAlphabets ProjectionPCPVisiblePacket ProjectionPCPShortNativeSlots
open ProjectionPCPIndexedWire

abbrev Raw := ProjectionPCPDecodedWire.Wire
abbrev OldAlice (t : Raw) := ProjectionPCPDecodedWire.Alice t
abbrev OldBob (t : Raw) := ProjectionPCPDecodedWire.Bob t
abbrev Column := ProjectionPCPVisibleTableRead.Column

def WellFormed (t : Raw) : Prop :=
  ∀ r ∈ t.2, ∃ x y, ∃ c : Column, r.1 = visibleKey (x,y,List.ofFn c)

theorem wellFormed_exact {X Y : Type} (xe : X ↪ Key) (ye : Y ↪ Key) (col : X → Y → Column)
    (ts : Tickets) (hs : ∀ j ∈ ts, ∃ p : X × Y, j.1 = packetKey xe ye col p) :
    WellFormed (table ts) := by
  intro r hr
  have hkey : r.1 ∈ ts.map Prod.fst :=
    (mem_row_key ts r.1).mp (List.mem_map.mpr ⟨r, hr, rfl⟩)
  obtain ⟨j, hj, hjr⟩ := List.mem_map.mp hkey
  obtain ⟨p, hp⟩ := hs j hj
  exact ⟨xe p.1, ye p.2, col p.1 p.2, hjr.symm.trans hp⟩

variable (t : Raw)

theorem leftIndices_eq :
    leftIndices (fromWire t) =
      ((aliceColumn (typedRows t)).map (aliceIndex (typedRows t))).toFinset := by
  simp only [leftIndices, fromWire, relabelTable, relabel, row, aliceColumn, List.map_map,
    Function.comp_def]

theorem rightIndices_eq :
    rightIndices (fromWire t) =
      ((bobColumn (typedRows t)).map (bobIndex (typedRows t))).toFinset := by
  simp only [rightIndices, fromWire, relabelTable, relabel, row, bobColumn, List.map_map,
    Function.comp_def]

theorem rawLeft_mem (x : OldAlice t) : x.val ∈ aliceColumn (typedRows t) :=
  List.mem_toFinset.mp x.property

theorem rawRight_mem (y : OldBob t) : y.val ∈ bobColumn (typedRows t) :=
  List.mem_toFinset.mp y.property

def leftEquiv : OldAlice t ≃ Alice (fromWire t) := by
  let emb (x : OldAlice t) : Alice (fromWire t) := ⟨aliceIndex (typedRows t) x.val, by
    rw [leftIndices_eq]
    exact List.mem_toFinset.mpr (List.mem_map_of_mem (rawLeft_mem t x))⟩
  refine Equiv.ofBijective emb ⟨?_, ?_⟩
  · intro x y h
    exact Subtype.ext ((alice_eq_iff _ (rawLeft_mem t x) (rawLeft_mem t y)).mp
      (congrArg Subtype.val h))
  · intro n
    have hn := Eq.mp (congrArg (fun s : Finset ℕ => n.val ∈ s) (leftIndices_eq t)) n.property
    obtain ⟨x, hx, hxn⟩ := List.mem_map.mp (List.mem_toFinset.mp hn)
    exact ⟨⟨x, List.mem_toFinset.mpr hx⟩, Subtype.ext hxn⟩

def rightEquiv : OldBob t ≃ Bob (fromWire t) := by
  let emb (y : OldBob t) : Bob (fromWire t) := ⟨bobIndex (typedRows t) y.val, by
    rw [rightIndices_eq]
    exact List.mem_toFinset.mpr (List.mem_map_of_mem (rawRight_mem t y))⟩
  refine Equiv.ofBijective emb ⟨?_, ?_⟩
  · intro x y h
    exact Subtype.ext ((bob_eq_iff _ (rawRight_mem t x) (rawRight_mem t y)).mp
      (congrArg Subtype.val h))
  · intro n
    have hn := Eq.mp (congrArg (fun s : Finset ℕ => n.val ∈ s) (rightIndices_eq t)) n.property
    obtain ⟨x, hx, hxn⟩ := List.mem_map.mp (List.mem_toFinset.mp hn)
    exact ⟨⟨x, List.mem_toFinset.mpr hx⟩, Subtype.ext hxn⟩

@[simp] theorem leftEquiv_apply (x : OldAlice t) :
    (leftEquiv t x).val = aliceIndex (typedRows t) x.val := rfl

@[simp] theorem rightEquiv_apply (y : OldBob t) :
    (rightEquiv t y).val = bobIndex (typedRows t) y.val := rfl

theorem rowImage_num (r : Row) : (rowImage t r).2.2.2 = r.2 := rfl

variable (ht : WellFormed t) (x : OldAlice t) (y : OldBob t)

include ht

theorem row_match_eq (c : Column) (r : Row) (hr : r ∈ t.2) :
    rowMatches (leftEquiv t x).val (rightEquiv t y).val c (rowImage t r) =
      (r.1 == visibleKey (x.val,y.val,List.ofFn c)) := by
  obtain ⟨u, v, d, hkey⟩ := ht r hr
  have himage : unpackTyped r = (u,v,d,r.2) := by
    obtain ⟨k,n⟩ := r
    change k = visibleKey (u,v,List.ofFn d) at hkey
    rw [hkey, unpackTyped_exact]
  have hmem : (u,v,d,r.2) ∈ typedRows t := List.mem_map.mpr ⟨r, hr, himage⟩
  have hu : u ∈ aliceColumn (typedRows t) := List.mem_map_of_mem hmem
  have hv : v ∈ bobColumn (typedRows t) := List.mem_map_of_mem hmem
  simp only [rowImage, himage, leftEquiv_apply, rightEquiv_apply, rowMatches, row, hkey]
  rw [Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq,
    (alice_eq_iff _ hu (rawLeft_mem t x)), (bob_eq_iff _ hv (rawRight_mem t y))]
  constructor
  · rintro ⟨hxu, hyv, hdc⟩
    rw [hxu, hyv, hdc]
  · intro h
    have hp := visibleKey.injective h
    exact ⟨congrArg Prod.fst hp, congrArg (fun p => p.2.1) hp,
      List.ofFn_injective (congrArg (fun p => p.2.2) hp)⟩

theorem candidate_eq (c : Column) :
    candidate (fromWire t) (leftEquiv t x).val (rightEquiv t y).val c =
      ProjectionPCPVisibleTableRead.candidate t x.val y.val c := by
  unfold candidate ProjectionPCPVisibleTableRead.candidate
    ProjectionPCPNativeTicketCorrect.tableWeight
  rw [fromWire_rows, List.find?_map, fromWire_denominator]
  have h := List.find?_congr
    (p₁ := rowMatches (leftEquiv t x).val (rightEquiv t y).val c ∘ rowImage t)
    (p₂ := fun r => r.1 == visibleKey (x.val,y.val,List.ofFn c)) (row_match_eq t ht x y c)
  rw [h]
  cases t.2.find? (fun r => r.1 == visibleKey (x.val,y.val,List.ofFn c)) <;> rfl

theorem readMass_eq :
    readMass (fromWire t) (leftEquiv t x).val (rightEquiv t y).val =
      ProjectionPCPVisibleTableRead.readMass t x.val y.val := by
  simp only [readMass, ProjectionPCPVisibleTableRead.readMass, candidate_eq t ht x y]

omit ht in
private theorem decide_equal {P Q : Prop} (dP : Decidable P) (dQ : Decidable Q)
    (h : P ↔ Q) : @decide P dP = @decide Q dQ :=
  Bool.eq_iff_iff.mpr ((@decide_eq_true_iff P dP).trans
    (h.trans (@decide_eq_true_iff Q dQ).symm))

theorem readBit_eq (a : Fin 4) :
    readBit (fromWire t) (leftEquiv t x).val (rightEquiv t y).val a =
      ProjectionPCPVisibleTableRead.readBit t x.val y.val a := by
  simp only [readBit, ProjectionPCPVisibleTableRead.readBit, oneMass,
    ProjectionPCPVisibleTableRead.oneMass, candidate_eq t ht x y]
  exact decide_equal _ _ Iff.rfl

theorem valid_fromWire (hValid : ProjectionPCPDecodedWire.Valid t) : Valid (fromWire t) := by
  unfold Valid
  change (∑ x : OldAlice t, ∑ y : OldBob t,
    (ProjectionPCPVisibleTableRead.readMass t x.val y.val : ℝ)) = 1 at hValid
  rw [← hValid]
  symm
  refine Fintype.sum_equiv (leftEquiv t) _ _ ?_
  intro a
  refine Fintype.sum_equiv (rightEquiv t) _ _ ?_
  intro b
  rw [readMass_eq t ht a b]

variable (hValid : ProjectionPCPDecodedWire.Valid t)
variable {B : Type} [Fintype B] (be : B ≃ Bool)

def supportIso :
    SupportIso (ProjectionPCPDecodedWire.asGame be t hValid)
      (asGame be (fromWire t) (valid_fromWire t ht hValid)) where
  left := leftEquiv t
  right := rightEquiv t
  mass x y := by
    change (ProjectionPCPVisibleTableRead.readMass t x.val y.val : ℝ) =
      (readMass (fromWire t) (leftEquiv t x).val (rightEquiv t y).val : ℝ)
    rw [readMass_eq t ht x y]
  check x y _ a b := by
    change decide (ProjectionPCPVisibleTableRead.readBit t x.val y.val a = be b) =
      decide (readBit (fromWire t) (leftEquiv t x).val (rightEquiv t y).val a = be b)
    rw [readBit_eq t ht x y]

theorem value_eq :
    entangledValue (ProjectionPCPDecodedWire.asGame be t hValid) =
      entangledValue (asGame be (fromWire t) (valid_fromWire t ht hValid)) :=
  (supportIso t ht hValid be).value_eq

theorem perfect_iff :
    ProjectionPCPShortXORInputs.PerfectPolicy (ProjectionPCPDecodedWire.asGame be t hValid) ↔
      ProjectionPCPShortXORInputs.PerfectPolicy
        (asGame be (fromWire t) (valid_fromWire t ht hValid)) :=
  (supportIso t ht hValid be).perfect_iff

omit ht in
def exactSupportIso {X Y : Type} (xe : X ↪ Key) (ye : Y ↪ Key) (col : X → Y → Column)
    (ts : Tickets) (hs : ∀ j ∈ ts, ∃ p : X × Y, j.1 = packetKey xe ye col p)
    (hn : ProjectionPCPDecodedWire.Valid (table ts)) :
    SupportIso (ProjectionPCPDecodedWire.asGame be (table ts) hn)
      (asGame be (fromWire (table ts))
        (valid_fromWire (table ts) (wellFormed_exact xe ye col ts hs) hn)) :=
  supportIso (table ts) (wellFormed_exact xe ye col ts hs) hn be

end Papers.LowTotalDegree.ProjectionPCPIndexedWireIso
