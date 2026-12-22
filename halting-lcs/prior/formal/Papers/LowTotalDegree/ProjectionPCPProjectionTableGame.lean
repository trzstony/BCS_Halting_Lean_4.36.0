module

public import Papers.LowTotalDegree.ProjectionPCPVisibleTableRead
public import Papers.LowTotalDegree.ProjectionPCPSupportGameIso
import Mathlib.Tactic

/-! Interpret the emitted table as the game, with no column oracle.
The only role of the source game is to certify normalization and equality
of supported sample laws. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPProjectionTableGame

open Finset QuantumParallelRepetition ProjectionPCPVisibleTableRead
open ProjectionPCPVisiblePacket ProjectionPCPNativeTicketTable ProjectionPCPNativeTicketCorrect
open ProjectionPCPSupportGameIso ProjectionPCPShortXORInputs

variable {X Y B : Type} [Fintype X] [Fintype Y] [Fintype B]

def tableGame (original : Game X Y (Fin 4) B) (xe : X ↪ Key) (ye : Y ↪ Key) (be : B ≃ Bool)
    (table : ℕ × List Row)
    (hw : ∀ x y, (readMass table (xe x) (ye y) : ℝ) = original.questionWeight x y) :
    Game X Y (Fin 4) B where
  questionWeight x y := (readMass table (xe x) (ye y) : ℝ)
  weight_nonneg x y := (hw x y).symm ▸ original.weight_nonneg x y
  weight_normalized := by simp only [hw, original.weight_normalized]
  predicate x y a b := decide (readBit table (xe x) (ye y) a = be b)

theorem check_is_projection (G : Game X Y (Fin 4) B) (xe : X ↪ Key) (ye : Y ↪ Key)
    (be : B ≃ Bool) (table : ℕ × List Row) (hw : ∀ x y,
      (readMass table (xe x) (ye y) : ℝ) = G.questionWeight x y) (x : X) (y : Y) (a : Fin 4) :
    ∃! b, (tableGame G xe ye be table hw).predicate x y a b = true := by
  refine ⟨be.symm (readBit table (xe x) (ye y) a), ?_, ?_⟩
  · change decide (readBit table (xe x) (ye y) a = be (be.symm _)) = true
    simp
  · intro b hb
    change decide (readBit table (xe x) (ye y) a = be b) = true at hb
    apply be.injective
    rw [Equiv.apply_symm_apply]
    exact (of_decide_eq_true hb).symm

section Transport

variable (G : Game X Y (Fin 4) B) (xe : X ↪ Key) (ye : Y ↪ Key) (be : B ≃ Bool)
  (col : X → Y → Column) (ts : Tickets)
  (hs : ∀ t ∈ ts, ∃ p : X × Y, t.1 = packetKey xe ye col p)
  (hw : ∀ x y, (tableWeight (table ts) (packetKey xe ye col (x, y)) : ℝ) = G.questionWeight x y)
  (hc : ∀ x y a b, G.predicate x y a b = decide (col x y a = be b))

include hs hw in
theorem table_mass (x : X) (y : Y) :
    (readMass (table ts) (xe x) (ye y) : ℝ) = G.questionWeight x y := by
  rw [readMass_eq xe ye col ts hs]
  exact hw x y

include hc in
def tableSupportIso :
    SupportIso G (tableGame G xe ye be (table ts) (table_mass G xe ye col ts hs hw)) where
  left := Equiv.refl X
  right := Equiv.refl Y
  mass x y := (table_mass G xe ye col ts hs hw x y).symm
  check x y hxy a b := by
    have hp : 0 < tableWeight (table ts) (packetKey xe ye col (x, y)) := by
      exact_mod_cast ((hw x y).symm ▸ hxy)
    change G.predicate x y a b = decide (readBit (table ts) (xe x) (ye y) a = be b)
    rw [hc, readBit_eq_of_pos xe ye col ts hs x y a hp]

end Transport

end Papers.LowTotalDegree.ProjectionPCPProjectionTableGame
