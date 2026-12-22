module

public import Papers.LowTotalDegree.ProjectionPCPTableAlphabets
public import Papers.LowTotalDegree.ProjectionPCPProjectionTableGame
import Mathlib.Tactic

/-! The emitted wire has its own game semantics, independent of the source
formula or private draws. On certified tables this game is isomorphic, on
its positive support, to the original game. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPDecodedWire

open Finset QuantumParallelRepetition ProjectionPCPNativeTicketTable
open ProjectionPCPVisibleTableRead ProjectionPCPVisiblePacket ProjectionPCPTableAlphabets
open ProjectionPCPProjectionTableGame ProjectionPCPSupportGameIso
open ProjectionPCPNativeTicketCorrect ProjectionPCPNativeTableUnpack

abbrev Wire := ℕ × List Row
abbrev Alice (t : Wire) := {a // a ∈ leftWords t}
abbrev Bob (t : Wire) := {b // b ∈ rightWords t}

def Valid (t : Wire) : Prop :=
  (∑ x : Alice t, ∑ y : Bob t, (readMass t x.val y.val : ℝ)) = 1

theorem readMass_nonneg (t : Wire) (x y : Key) : 0 ≤ readMass t x y := by
  apply sum_nonneg
  intro c _
  unfold candidate tableWeight
  split
  · exact le_rfl
  · exact div_nonneg (by positivity) (by positivity)

def asGame {B : Type} [Fintype B] (be : B ≃ Bool) (t : Wire) (h : Valid t) :
    Game (Alice t) (Bob t) (Fin 4) B where
  questionWeight x y := readMass t x.val y.val
  weight_nonneg x y := by exact_mod_cast readMass_nonneg t x.val y.val
  weight_normalized := h
  predicate x y a b := decide (readBit t x.val y.val a = be b)

theorem isProjection {B : Type} [Fintype B] (be : B ≃ Bool) (t : Wire) (h : Valid t)
    (x : Alice t) (y : Bob t) (a : Fin 4) :
    ∃! b, (asGame be t h).predicate x y a b = true := by
  let r := readBit t x.val y.val a
  refine ⟨be.symm r, ?_, ?_⟩
  · change decide (r = be (be.symm r)) = true
    simp
  · intro b hb
    apply be.injective
    change decide (r = be b) = true at hb
    rw [Equiv.apply_symm_apply]
    exact (of_decide_eq_true hb).symm

variable {X Y B : Type} [Fintype X] [Fintype Y] [Fintype B]
  (G : Game X Y (Fin 4) B) (xe : X ↪ Key) (ye : Y ↪ Key)
  (col : X → Y → Column) (ts : Tickets)
  (hs : ∀ t ∈ ts, ∃ p : X × Y, t.1 = packetKey xe ye col p)
  (hl : ∀ x, ∃ y, packetKey xe ye col (x, y) ∈ ts.map Prod.fst)
  (hr : ∀ y, ∃ x, packetKey xe ye col (x, y) ∈ ts.map Prod.fst)
  (hw : ∀ x y, (tableWeight (table ts) (packetKey xe ye col (x, y)) : ℝ) = G.questionWeight x y)

local notation "EL" => leftWordEquiv xe ye col ts hs hl
local notation "ER" => rightWordEquiv xe ye col ts hs hr

include hs hl hr hw in
theorem valid_of_exact : Valid (table ts) := by
  unfold Valid
  rw [← G.weight_normalized]
  symm
  refine Fintype.sum_equiv EL _ _ ?_
  intro x
  refine Fintype.sum_equiv ER _ _ ?_
  intro y
  exact (table_mass G xe ye col ts hs hw x y).symm

variable (be : B ≃ Bool) (hc : ∀ x y a b, G.predicate x y a b = decide (col x y a = be b))

include hc in
def decodedIso :
    SupportIso G (asGame be (table ts) (valid_of_exact G xe ye col ts hs hl hr hw)) where
  left := EL
  right := ER
  mass x y := (table_mass G xe ye col ts hs hw x y).symm
  check x y hxy a b := by
    have hp : 0 < tableWeight (table ts) (packetKey xe ye col (x, y)) := by
      exact_mod_cast ((hw x y).symm ▸ hxy)
    change G.predicate x y a b = decide (readBit (table ts) (xe x) (ye y) a = be b)
    rw [hc, readBit_eq_of_pos xe ye col ts hs x y a hp]

end Papers.LowTotalDegree.ProjectionPCPDecodedWire
