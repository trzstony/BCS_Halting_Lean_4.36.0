module

public import Papers.LowTotalDegree.ProjectionPCPNativeTableUnpack
public import Papers.LowTotalDegree.ProjectionPCPVisibleTableRead
import Mathlib.Tactic

/-! The independently visible wire alphabets can be read from the table
alone. Every exact emitted name survives rational deduplication. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPTableAlphabets

open Finset ProjectionPCPNativeTicketTable ProjectionPCPNativeTicketCorrect
open ProjectionPCPNativeTableUnpack ProjectionPCPVisiblePacket ProjectionPCPShortNativeSlots

def leftWords (t : ℕ × List Row) : Finset Key :=
  ((typedRows t).map Prod.fst).toFinset

def rightWords (t : ℕ × List Row) : Finset Key :=
  ((typedRows t).map (fun r => r.2.1)).toFinset

variable {X Y : Type} (xe : X ↪ Key) (ye : Y ↪ Key)
  (col : X → Y → Fin 4 → Bool) (ts : Tickets)

theorem mem_row_key (key : Key) : key ∈ (rows ts).map Prod.fst ↔ key ∈ ts.map Prod.fst := by
  simp only [rows, List.map_map, Function.comp_def]
  exact mem_firstKeys ts key

theorem exists_typedRow (x : X) (y : Y)
    (hm : packetKey xe ye col (x, y) ∈ ts.map Prod.fst) :
    ∃ n, (xe x, ye y, col x y, n) ∈ typedRows (table ts) := by
  obtain ⟨r, hr, he⟩ := List.mem_map.mp ((mem_row_key ts _).mpr hm)
  refine ⟨r.2, List.mem_map.mpr ⟨r, hr, ?_⟩⟩
  obtain ⟨rkey, rn⟩ := r
  change rkey = packetKey xe ye col (x, y) at he
  subst rkey
  exact unpackTyped_exact _ _ _ _

variable (hs : ∀ t ∈ ts, ∃ p : X × Y, t.1 = packetKey xe ye col p)
  (hl : ∀ x, ∃ y, packetKey xe ye col (x, y) ∈ ts.map Prod.fst)
  (hr : ∀ y, ∃ x, packetKey xe ye col (x, y) ∈ ts.map Prod.fst)

include hs in
theorem typedRow_from_wire (r : TypedRow) (hm : r ∈ typedRows (table ts)) :
    ∃ x y, r.1 = xe x ∧ r.2.1 = ye y ∧ r.2.2.1 = col x y := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
  change a ∈ rows ts at ha
  have hp : a.1 ∈ ts.map Prod.fst := (mem_row_key ts _).mp (List.mem_map.mpr ⟨a, ha, rfl⟩)
  obtain ⟨t, ht, hta⟩ := List.mem_map.mp hp
  obtain ⟨⟨x,y⟩, he⟩ := hs t ht
  obtain ⟨ak, an⟩ := a
  change t.1 = ak at hta
  have hek : ak = visibleKey (xe x, ye y, List.ofFn (col x y)) := hta.symm.trans he
  rw [hek, unpackTyped_exact]
  exact ⟨x, y, rfl, rfl, rfl⟩

include hs hl in
def leftWordEquiv : X ≃ {w // w ∈ leftWords (table ts)} := by
  let f (x : X) : {w // w ∈ leftWords (table ts)} := ⟨xe x, by
    obtain ⟨y, hy⟩ := hl x
    obtain ⟨n, hn⟩ := exists_typedRow xe ye col ts x y hy
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hn, rfl⟩)⟩
  refine Equiv.ofBijective f ⟨fun i j h => xe.injective (congrArg Subtype.val h), ?_⟩
  intro w
  obtain ⟨r, hr', hword⟩ := List.mem_map.mp (List.mem_toFinset.mp w.property)
  obtain ⟨x, y, hx, hy, hc⟩ := typedRow_from_wire xe ye col ts hs r hr'
  exact ⟨x, Subtype.ext (hx.symm.trans hword)⟩

include hs hr in
def rightWordEquiv : Y ≃ {w // w ∈ rightWords (table ts)} := by
  let f (y : Y) : {w // w ∈ rightWords (table ts)} := ⟨ye y, by
    obtain ⟨x, hx⟩ := hr y
    obtain ⟨n, hn⟩ := exists_typedRow xe ye col ts x y hx
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hn, rfl⟩)⟩
  refine Equiv.ofBijective f ⟨fun i j h => ye.injective (congrArg Subtype.val h), ?_⟩
  intro w
  obtain ⟨r, hr', hword⟩ := List.mem_map.mp (List.mem_toFinset.mp w.property)
  obtain ⟨x, y, hx, hy, hc⟩ := typedRow_from_wire xe ye col ts hs r hr'
  exact ⟨y, Subtype.ext (hy.symm.trans hword)⟩

end Papers.LowTotalDegree.ProjectionPCPTableAlphabets
