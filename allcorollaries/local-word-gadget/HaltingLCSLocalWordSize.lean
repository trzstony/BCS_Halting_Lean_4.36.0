import HaltingLCSSupportedWord

/-! Bounded template sizes for one actual local word gadget. These are
finite cardinality estimates and do not assert a global runtime bound. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
open scoped BigOperators

namespace HaltingLCS.LocalWord

open Papers.LowTotalDegree.BCSHalting
open BaseSlofstraCompiler

variable {I : Type}

def varEquiv (n : ℕ) :
    Var I n ≃ I ⊕ I ⊕ (I × I) ⊕ Unit ⊕ Bool ⊕ I ⊕ (Bool × InnerPos n) where
  toFun
    | .x i => .inl i
    | .y i => .inr (.inl i)
    | .b i j => .inr (.inr (.inl (i,j)))
    | .s => .inr (.inr (.inr (.inl ())))
    | .d b => .inr (.inr (.inr (.inr (.inl b))))
    | .z i => .inr (.inr (.inr (.inr (.inr (.inl i)))))
    | .mid b j => .inr (.inr (.inr (.inr (.inr (.inr (b,j))))))
  invFun
    | .inl i => .x i
    | .inr (.inl i) => .y i
    | .inr (.inr (.inl (i,j))) => .b i j
    | .inr (.inr (.inr (.inl ()))) => .s
    | .inr (.inr (.inr (.inr (.inl b)))) => .d b
    | .inr (.inr (.inr (.inr (.inr (.inl i))))) => .z i
    | .inr (.inr (.inr (.inr (.inr (.inr (b,j)))))) => .mid b j
  left_inv := by intro i; cases i <;> rfl
  right_inv := by rintro (a | a | ⟨a,b⟩ | ⟨⟩ | a | a | ⟨a,b⟩) <;> rfl

theorem inner_count (n : ℕ) : Fintype.card (InnerPos n) ≤ n + 1 := by
  exact (Fintype.card_le_of_injective (α := InnerPos n) (β := Fin (n + 1))
    Subtype.val Subtype.val_injective).trans_eq (Fintype.card_fin (n + 1))

variable [Fintype I]

theorem var_count (n : ℕ) :
    Fintype.card (Var I n) ≤
      (Fintype.card I) ^ 2 + 3 * Fintype.card I + 3 + 2 * (n + 1) := by
  have hs := inner_count n
  rw [Fintype.card_congr (varEquiv n)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_bool, pow_two]
  omega

theorem conj_count (n : ℕ) :
    Fintype.card (ConjIdx I n) = 3 * Fintype.card I + 2 * n := by
  simp only [ConjIdx, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  omega

theorem row_count_alphabet (n : ℕ) :
    Fintype.card (LRow I n) ≤ 9 * (Fintype.card I) ^ 2 + 45 * Fintype.card I + 30 * n + 40 := by
  have hc := conj_count (I := I) n
  have hv := var_count (I := I) n
  simp only [LRow, FinalRow, NiceExtra, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    pow_two] at *
  omega

omit [Fintype I] in
theorem supported_row_count [DecidableEq I] (w : List I) (N : ℕ) (h : w.length ≤ N) :
    Fintype.card (LRow (Names w) (supportedWord w).length) ≤ 9 * N ^ 2 + 75 * N + 40 := by
  have hs : Fintype.card (Names w) ≤ N := by
    simpa using (List.toFinset_card_le (l := w)).trans h
  have hn : (supportedWord w).length ≤ N := by simpa using h
  apply (row_count_alphabet (I := Names w) (supportedWord w).length).trans
  have hs2 : (Fintype.card (Names w)) ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hs _
  omega

end HaltingLCS.LocalWord
