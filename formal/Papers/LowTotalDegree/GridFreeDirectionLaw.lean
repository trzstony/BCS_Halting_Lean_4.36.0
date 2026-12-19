module

public import Papers.LowTotalDegree.GridHyperplaneLaw
import Mathlib.Tactic

/-! Under a uniform omitted direction and a uniform unomitted one,
the latter direction is uniform in the original grid. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Finset Function
open scoped BigOperators

variable {D : Type} [DecidableEq D] [Fintype D]

theorem card_freeDirections (i : D) : Fintype.card (FreeDirections i) = Fintype.card D - 1 := by
  rw [show Fintype.card (FreeDirections i) = Fintype.card {j : D // ¬ j = i} from rfl,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq]

theorem sum_freeDirections (i : D) (f : D → ℝ) :
    (∑ j : FreeDirections i, f j.val) = (∑ j, f j) - f i := by
  have he : (∑ j ∈ (univ : Finset D).erase i, f j) =
      ∑ j : FreeDirections i, f j.val :=
    Finset.sum_subtype _ (fun x => by simp) _
  rw [← he, eq_sub_iff_add_eq]
  exact sum_erase_add _ _ (mem_univ i)

theorem expect_freeDirections (hD : 1 < Fintype.card D) (f : D → ℝ) :
    (𝔼 i : D, 𝔼 j : FreeDirections i, f j.val) = 𝔼 j : D, f j := by
  have hd : 1 ≤ Fintype.card D := le_of_lt hD
  have hn : (1 : ℝ) < Fintype.card D := by exact_mod_cast hD
  have hp : (0 : ℝ) < Fintype.card D := by linarith
  simp only [Fintype.expect_eq_sum_div_card, card_freeDirections, sum_freeDirections,
    Nat.cast_sub hd, Nat.cast_one]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [ne_of_gt hp, ne_of_gt (sub_pos.mpr hn)]

end Papers.LowTotalDegree.Grid
