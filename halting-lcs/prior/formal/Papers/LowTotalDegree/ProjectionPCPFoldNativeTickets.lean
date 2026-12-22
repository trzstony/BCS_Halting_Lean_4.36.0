module

public import Papers.LowTotalDegree.ProjectionPCPFoldNativeSupport
public import Papers.LowTotalDegree.ProjectionPCPFoldNativeTable
public import Papers.LowTotalDegree.ProjectionPCPTableEdgeCorrespondence
import Mathlib.Tactic

/-! Connect the packed rational ticket table to the actual normalized
folded Bell score. The fixed native compiler and the mathematical source
game refer to the same retained integer rows. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFoldNativeTickets

open Finset QuantumParallelRepetition
open BCSHalting.ThreePlayerXORFolded BCSHalting.ThreePlayerXORNative
open ProjectionPCPFoldNativeRows ProjectionPCPFoldNativeKernel ProjectionPCPFoldNativeScore
open ProjectionPCPFoldNativeRepeated ProjectionPCPFoldNativeSupport ProjectionPCPFoldNativeTable
open ProjectionPCPNativeTicketTable ProjectionPCPNativeTicketCorrect
open ProjectionPCPNativeTableUnpack ProjectionPCPVisiblePacket ProjectionPCPTableAlphabets
open ProjectionPCPTableEdgeCorrespondence ProjectionPCPCompactXOR ProjectionPCPShortNativeSlots

variable {X Y : Type} (xe : X ↪ Key) (ye : Y ↪ Key) (col : X → Y → Column) (ts : Tickets)

def ticketMass (x : X) (y : Y) : ℕ :=
  numerator (ts, packetKey xe ye col (x, y))

private theorem projectionRow_key (r : ProjectionPCPNativeTicketTable.Row) (hr : r ∈ rows ts) :
    r.1 ∈ ts.map Prod.fst :=
  (mem_row_key ts _).mp (List.mem_map.mpr ⟨r, hr, rfl⟩)

theorem tableWeight_eq_num (key : Key) (hp : ∀ t ∈ ts, 0 < t.2) :
    tableWeight (table ts) key = (numerator (ts, key) : ℚ) / denominator ts :=
  (tableWeight_exact ts hp key).trans (numerator_ratio ts hp key).symm

private theorem projectionRow_origin
    (hs : ∀ t ∈ ts, ∃ e : X × Y, t.1 = packetKey xe ye col e)
    (r : ProjectionPCPNativeTicketTable.Row) (hr : r ∈ rows ts) :
    ∃ e : X × Y, r = (packetKey xe ye col e, ticketMass xe ye col ts e.1 e.2) := by
  obtain ⟨t, ht, he⟩ := List.mem_map.mp (projectionRow_key ts r hr)
  obtain ⟨e, hp⟩ := hs t ht
  have hk : r.1 = packetKey xe ye col e := he.symm.trans hp
  have hn : r.2 = numerator (ts, r.1) := by
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hr
    rfl
  exact ⟨e, Prod.ext hk (hn.trans (congrArg (fun key => numerator (ts, key)) hk))⟩

private theorem typedRow_from_edge (e : X × Y) (h : packetKey xe ye col e ∈ ts.map Prod.fst) :
    concreteRow xe ye col (ticketMass xe ye col ts) e ∈ typedRows (table ts) := by
  obtain ⟨r, hr, he⟩ := List.mem_map.mp ((mem_row_key ts _).mpr h)
  have hnr : r.2 = numerator (ts, r.1) := by
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hr
    rfl
  refine List.mem_map.mpr ⟨r, hr, ?_⟩
  have hp : r = (packetKey xe ye col e, ticketMass xe ye col ts e.1 e.2) :=
    Prod.ext he (hnr.trans (congrArg (fun key => numerator (ts, key)) he))
  rw [hp]
  exact unpackTyped_exact _ _ _ _

theorem typedRows_positions
    (hp : ∀ t ∈ ts, 0 < t.2) (hs : ∀ t ∈ ts, ∃ e : X × Y, t.1 = packetKey xe ye col e) :
    ∃ e : Fin (typedRows (table ts)).length ≃ PositiveEdge (ticketMass xe ye col ts),
      ∀ i, (typedRows (table ts))[i] =
        concreteRow xe ye col (ticketMass xe ye col ts) (e i).val := by
  let repack (a : ProjectionPCPFoldNativeRows.Row) : Key :=
    visibleKey (a.1, a.2.1, List.ofFn a.2.2.1)
  have hu (r : ProjectionPCPNativeTicketTable.Row) (hr : r ∈ rows ts) :
      ∃ e : X × Y, unpackTyped r = concreteRow xe ye col (ticketMass xe ye col ts) e ∧
        r.1 = packetKey xe ye col e := by
    obtain ⟨e, rfl⟩ := projectionRow_origin xe ye col ts hs r hr
    exact ⟨e, unpackTyped_exact _ _ _ _, rfl⟩
  have hkeys : ((typedRows (table ts)).map repack) = (rows ts).map Prod.fst := by
    simp only [typedRows, table, List.map_map]
    apply List.map_congr_left
    intro r hr
    obtain ⟨e, he, hk⟩ := hu r hr
    change repack (unpackTyped r) = r.1
    rw [he, hk]
    rfl
  have hn : (typedRows (table ts)).Nodup :=
    List.Nodup.of_map repack (hkeys.symm ▸ rows_nodup ts)
  apply exists_positiveRowEnumeration xe ye col (ticketMass xe ye col ts)
    xe.injective ye.injective _ hn
  intro r
  constructor
  · intro hr
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    obtain ⟨e, he, hk⟩ := hu a ha
    have hk' : packetKey xe ye col e ∈ ts.map Prod.fst := hk ▸ projectionRow_key ts a ha
    have hwp := mass_pos_of_key ts hp _ hk'
    rw [tableWeight_eq_num ts _ hp] at hwp
    have ht : 0 < ticketMass xe ye col ts e.1 e.2 := by
      have hd : (0 : ℚ) < denominator ts := by exact_mod_cast denominator_pos ts hp
      exact_mod_cast (div_pos_iff_of_pos_right hd).mp hwp
    exact ⟨⟨e, ht⟩, he.symm⟩
  · rintro ⟨⟨e, he⟩, rfl⟩
    have hwp : 0 < tableWeight (table ts) (packetKey xe ye col e) := by
      rw [tableWeight_eq_num ts _ hp]
      exact div_pos (by exact_mod_cast he) (by exact_mod_cast denominator_pos ts hp)
    exact typedRow_from_edge xe ye col ts e (key_of_mass_pos ts _ hwp)

variable [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

theorem nativeScore_foldTickets_eq_Bell (G : Game X Y (Fin 4) (ZMod 2))
    (hp : ∀ t ∈ ts, 0 < t.2) (hs : ∀ t ∈ ts, ∃ e : X × Y, t.1 = packetKey xe ye col e)
    (hw : ∀ x y, (tableWeight (table ts) (packetKey xe ye col (x, y)) : ℝ) = G.questionWeight x y)
    (π : X → Y → Fin 4 → ZMod 2) (hπ : ∀ x y a, π x y a = if col x y a then 1 else 0)
    {k : ℕ} {r : ℚ} (K : FixedKernel k r) (c : Questions → ℚ) :
    (nativeScore (foldTable k (kernelRows K) (table ts)) c : ℝ) =
      ∑ q : Displayed ((Fin k → X) × (Fin k → Y)) (0 : Alice k) (0 : Bob k),
        coefficient (G.repeat k) (fun x y a i => π (x i) (y i) (a i)) 0 0 (r : ℝ) q *
          (c (foldedQuestions (repeatedRows xe ye col (ticketMass xe ye col ts) q.1) q.2) : ℝ) := by
  obtain ⟨e, he⟩ := typedRows_positions xe ye col ts hp hs
  exact nativeScore_eq_repeatedBell G xe ye col (ticketMass xe ye col ts)
    (denominator ts) k K (denominator_pos ts hp) (typedRows (table ts)) e he
    (fun x y => by rw [← hw, tableWeight_eq_num ts _ hp, Rat.cast_div, Rat.cast_natCast,
      Rat.cast_natCast, ticketMass]) π hπ c

end Papers.LowTotalDegree.ProjectionPCPFoldNativeTickets
