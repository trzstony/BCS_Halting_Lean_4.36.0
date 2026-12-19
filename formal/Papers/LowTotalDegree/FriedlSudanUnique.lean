module

public import Papers.LowTotalDegree.EndToEnd
public import Papers.LowTotalDegree.FriedlSudanSampling
import Mathlib.Tactic

/-! Unique decoding on one parameterized line, in the exact counting conventions of
the bilinear surface proof. -/

@[expose] public section

namespace Papers.LowTotalDegree.FriedlSudanProof

open Finset Polynomial

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- Hamming error counted on the full field. -/
def errors (f g : F → F) : ℕ := (univ.filter fun t => f t ≠ g t).card

omit [Field F] in
theorem errors_le_triangle (f g h : F → F) :
    errors f h ≤ errors f g + errors g h := by
  classical
  unfold errors
  have hl : univ.filter (fun t => f t ≠ h t) ⊆
      (univ.filter fun t => f t ≠ g t) ∪ (univ.filter fun t => g t ≠ h t) := by
    intro t ht
    simp only [mem_filter, mem_univ, true_and] at ht
    by_cases he : f t = g t <;> simp_all [mem_union, mem_filter]
  exact (card_le_card hl).trans (card_union_le _ _)

/-- A different degree-d line polynomial disagrees in at least q−d locations. -/
theorem errors_poly_ge {d : ℕ} {p q : Polynomial F} (hp : p.natDegree ≤ d)
    (hq : q.natDegree ≤ d) (hne : p ≠ q) :
    Fintype.card F - d ≤ errors p.eval q.eval := by
  have h := card_agree_le hp hq hne
  have hs : (univ.filter fun t : F => p.eval t = q.eval t).card + errors p.eval q.eval =
      Fintype.card F := by
    unfold errors
    rw [← card_univ (α := F)]
    exact card_filter_add_card_filter_not _
  omega

/-- A best fit is forced when another candidate is within half the designed distance. -/
theorem best_eq_of_error {d : ℕ} {p q : Polynomial F} (hp : p.natDegree ≤ d)
    (hq : q.natDegree ≤ d) (f : F → F)
    (hmin : errors p.eval f ≤ errors q.eval f)
    (hclose : 2 * errors q.eval f + d < Fintype.card F) : p = q := by
  by_contra hne
  have h1 := errors_poly_ge hp hq hne
  have h2 := errors_le_triangle p.eval f q.eval
  have hsym : errors f q.eval = errors q.eval f := by
    unfold errors
    congr 1
    ext t
    simp only [mem_filter]
    exact and_congr_right fun _ => not_congr eq_comm
  rw [hsym] at h2
  omega

end Papers.LowTotalDegree.FriedlSudanProof
