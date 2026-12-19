module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! The final sampled group is uniform after fixing two distinct
groups and choosing an axis in an unfixed group. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Finset
open scoped BigOperators

abbrev GroupTriple :=
  {p : Fin 4 × Fin 4 × Fin 4 // p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2}

def survivingGroup (t : GroupTriple) : Fin 4 := t.val.2.2

theorem groupTriple_card : Fintype.card GroupTriple = 24 := by decide

theorem survivingGroup_fiber (i : Fin 4) :
    (univ.filter (fun t : GroupTriple => survivingGroup t = i)).card = 6 := by
  fin_cases i <;> decide

theorem survivingGroup_uniform (f : Fin 4 → ℝ) :
    (𝔼 t : GroupTriple, f (survivingGroup t)) = 𝔼 i, f i := by
  have hSum : (∑ t : GroupTriple, f (survivingGroup t)) = 6 * ∑ i : Fin 4, f i := by
    have hf : (∑ t : GroupTriple, f (survivingGroup t)) =
        ∑ i : Fin 4, ∑ t ∈ univ.filter (fun t => survivingGroup t = i), f (survivingGroup t) := by
      simpa using
        (Finset.sum_fiberwise_eq_sum_filter univ univ survivingGroup
          (fun t => f (survivingGroup t))).symm
    rw [hf]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hConst (t : GroupTriple) (ht : t ∈ univ.filter (fun t => survivingGroup t = i)) :
        f (survivingGroup t) = f i := congrArg f (Finset.mem_filter.mp ht).2
    rw [Finset.sum_congr rfl hConst, Finset.sum_const, survivingGroup_fiber, nsmul_eq_mul]
    norm_num
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, hSum, groupTriple_card,
    Fintype.card_fin]
  ring

end Papers.LowTotalDegree.Grid
