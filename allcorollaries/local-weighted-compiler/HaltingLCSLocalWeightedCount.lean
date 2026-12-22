import HaltingLCSLocalWeightedLayout

/-! The bound on the number of rows does not depend on the least atom
of the input law, and the number of marker rows is literally constant. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000

namespace HaltingLCS.LocalWeighted

open Papers.LowTotalDegree.BCSHalting Finset
open HaltingGroupWitness (Word Letter expand wordInverse markedRelators)
open BaseSlofstraCompiler
open scoped BigOperators

variable {I R : Type} [DecidableEq I] (rels : R → Word I) (W : Word I)

theorem expand_length (w : Word I) : (expand w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨i, b⟩ := a
    cases b <;> simp [ih] <;> omega

theorem rewritten_length (L : ℕ) (hRel : ∀ r, (rels r).length ≤ L)
    (k : R ⊕ Unit) :
    (rewritten rels W k).length ≤ max (2 * L) (4 * W.length + 3) := by
  rcases k with k | b
  · change (expand (rels k)).length ≤ _
    rw [expand_length]
    have hk := hRel k
    omega
  · simp [rewritten, markedRelators, expand_length, wordInverse]
    omega

theorem marker_row_count : Fintype.card MarkerRow = 75 := by decide

def gadgetBound (L m : ℕ) : ℕ :=
  let n := max (2 * L) (4 * m + 3)
  max 75 (9 * n ^ 2 + 75 * n + 40)

theorem local_row_count (L : ℕ) (hRel : ∀ r, (rels r).length ≤ L) (s : R ⊕ Bool) :
    Fintype.card (localRow rels W s) ≤ gadgetBound L W.length := by
  rcases s with s | (_ | _)
  · exact (LocalWord.supported_row_count _ _ (rewritten_length rels W L hRel (.inl s))).trans
      (le_max_right _ _)
  · exact (LocalWord.supported_row_count _ _ (rewritten_length rels W L hRel (.inr ()))).trans
      (le_max_right _ _)
  · change Fintype.card MarkerRow ≤ _
    exact marker_row_count.le.trans (le_max_left _ _)

variable [Fintype R] [DecidableEq R]

theorem global_row_count (L : ℕ) (hRel : ∀ r, (rels r).length ≤ L) :
    Fintype.card (GlobalRow rels W) ≤ (Fintype.card R + 2) * gadgetBound L W.length := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _s : R ⊕ Bool, gadgetBound L W.length :=
      Finset.sum_le_sum fun s _ => local_row_count rels W L hRel s
    _ = _ := by simp [Fintype.card_sum]

end HaltingLCS.LocalWeighted
