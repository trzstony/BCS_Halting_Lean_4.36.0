module

public import Papers.LowTotalDegree.ProjectionPCPDyadicSampler
import Mathlib.Tactic

/-! The counted fair-bit implementation realizes the dyadic game exactly
when supplied the visible table of integer weights. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPDyadicCountedGame

open Finset QuantumParallelRepetition ProjectionPCPDyadicSampler ProjectionPCPDyadicGame
open scoped BigOperators

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable {G : Game X Y A B} {b : ℕ}

def table (R : Rounded G b) : List (Live G × ℕ) :=
  (univ : Finset (Live G)).toList.map (fun z => (z, R.numerator z))

theorem table_total (R : Rounded G b) : total (table R) = 2 ^ b := by
  simpa only [table, total, List.map_map, Function.comp_apply, sum_map_toList] using R.numerator_sum

theorem table_length (R : Rounded G b) : (table R).length = Fintype.card (Live G) := by
  simp [table]

/-- On the concrete rounded game's table, the same bounded scan draws its
exact law, without searching the space of bit words. -/
theorem sample_game (R : Rounded G b) (f : X × Y → ℝ) :
    (𝔼 t : Fin b → Bool, f (sample (table R) (table_total R) t).val) =
      ∑ x, ∑ y, R.game.questionWeight x y * f (x,y) := by
  refine (sample_law (table R) (table_total R) (fun z : Live G => f z.val)).trans ?_
  change _ = ∑ x, ∑ y, R.fullWeight (x,y) * f (x,y)
  rw [R.fullWeight_sum]
  simp only [table, List.map_map, Function.comp_apply, sum_map_toList, sum_div]
  apply sum_congr rfl
  intro z _
  unfold Rounded.probability
  ring

theorem comparisons_game (R : Rounded G b) (i : Fin (total (table R))) :
    (drawCounted (table R) i).2 ≤ Fintype.card (Live G) :=
  (comparisons_le _ i).trans_eq (table_length R)

end Papers.LowTotalDegree.ProjectionPCPDyadicCountedGame
