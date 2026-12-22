module

public import Papers.LowTotalDegree.GridFourGroupLaw
public import Papers.LowTotalDegree.GridHyperplaneLaw
import Mathlib.Tactic

/-! The sequential sampling law used by two CMS restrictions. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Finset Function
open scoped BigOperators

abbrev SecondFreeGroup (i j : Fin 4) := {l : Fin 4 // i ≠ l ∧ j ≠ l}

def groupTripleEquiv :
    (Σ i : Fin 4, Σ j : FreeDirections i, SecondFreeGroup i j.val) ≃ GroupTriple where
  toFun x := ⟨(x.1, x.2.1.val, x.2.2.val), x.2.1.property.symm, x.2.2.property⟩
  invFun x := ⟨x.val.1, ⟨x.val.2.1, x.property.1.symm⟩, ⟨x.val.2.2, x.property.2⟩⟩
  left_inv x := by rcases x with ⟨i, ⟨j, hj⟩, ⟨k, hk⟩⟩; rfl
  right_inv x := by rcases x with ⟨⟨i, j, k⟩, h⟩; rfl

theorem first_free_card (i : Fin 4) : Fintype.card (FreeDirections i) = 3 := by
  fin_cases i <;> decide

theorem second_free_card (i : Fin 4) (j : FreeDirections i) :
    Fintype.card (SecondFreeGroup i j.val) = 2 := by
  let e : SecondFreeGroup i j.val ≃ {x : Fin 4 // ¬ (x = i ∨ x = j.val)} :=
    Equiv.subtypeEquivRight (fun x => by simp only [not_or, ne_comm])
  rw [Fintype.card_congr e, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq_or_eq_of_ne j.property.symm]
  decide

theorem sequential_remaining_uniform (f : Fin 4 → ℝ) :
    (𝔼 i : Fin 4, 𝔼 j : FreeDirections i, 𝔼 l : SecondFreeGroup i j.val, f l.val) =
      𝔼 l, f l := by
  have hsum : (∑ i : Fin 4, ∑ j : FreeDirections i, ∑ l : SecondFreeGroup i j.val, f l.val) =
      ∑ t : GroupTriple, f (survivingGroup t) := by
    calc
      _ = ∑ p : (Σ i : Fin 4, Σ j : FreeDirections i, SecondFreeGroup i j.val), f p.2.2.val := by
        simp only [Fintype.sum_sigma]
      _ = _ := Fintype.sum_equiv groupTripleEquiv _ _ (fun _ => rfl)
  rw [← survivingGroup_uniform f]
  simp only [Fintype.expect_eq_sum_div_card, first_free_card, second_free_card,
    Fintype.card_fin, groupTriple_card, Nat.cast_ofNat]
  simp only [← Finset.sum_div, div_div, hsum]
  norm_num

end Papers.LowTotalDegree.Grid
