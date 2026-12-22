module

public import Papers.LowTotalDegree.BCSHalting.EJKassabovValuationCells
import Mathlib.Tactic

/-! Disjointness and the finite-height restriction for Kassabov's
valuation cells. A nonzero cutoff character occupies exactly one
of the A, B, C, D cases. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.EJKassabovCellPartition

open EJKassabovDualOrder EJKassabovValuationCells

variable {X : Type*}

def finiteA (N : ℕ) (p : Pair X) := ∃ m ≤ N, cellA p m
def finiteB (N : ℕ) (p : Pair X) := ∃ m ≤ N, cellB p m
def finiteC (N : ℕ) (p : Pair X) := ∃ m ≤ N, cellC p m

theorem higher_not_first {a : Character X} {m} (h : vanishesBelow a (m + 1)) :
    ¬ firstDegree a m := by
  rintro ⟨_, w, hw, hn⟩
  exact hn (h w (by omega))

theorem vanishesBelow_mono {a : Character X} {m n : ℕ} (h : m ≤ n) :
    vanishesBelow a n → vanishesBelow a m := fun hv w hw => hv w (lt_of_lt_of_le hw h)

theorem A_not_B {p : Pair X} {m n} (ha : cellA p m) : ¬ cellB p n := by
  intro hb
  have he := firstDegree_unique ha.2.2 hb.2.2
  subst n
  exact higher_not_first ha.2.1 hb.2.1

theorem C_not_B {p : Pair X} {m n} (hc : cellC p m) : ¬ cellB p n := by
  intro hb
  have he := firstDegree_unique hc.2.2 hb.2.1
  subst n
  exact higher_not_first hc.2.1 hb.2.2

theorem A_not_C {p : Pair X} {m n} (ha : cellA p m) : ¬ cellC p n := by
  intro hc
  by_cases h : m ≤ n
  · exact higher_not_first (vanishesBelow_mono (by omega) hc.2.1) ha.2.2
  · exact higher_not_first (vanishesBelow_mono (by omega) ha.2.1) hc.2.2

theorem A_not_D {p : Pair X} {m} (ha : cellA p m) : ¬ cellD p := by
  rintro (h | h)
  · exact h (ha.2.1 [] (by simp))
  · exact h (ha.2.2.1 [] (by simpa using ha.1))

theorem B_not_D {p : Pair X} {m} (hb : cellB p m) : ¬ cellD p := by
  rintro (h | h)
  · exact h (hb.2.1.1 [] (by simpa using hb.1))
  · exact h (hb.2.2.1 [] (by simpa using hb.1))

theorem C_not_D {p : Pair X} {m} (hc : cellC p m) : ¬ cellD p := by
  rintro (h | h)
  · exact A_not_D hc (Or.inr h)
  · exact A_not_D hc (Or.inl h)

theorem zero_not_D {p : Pair X} {N} (hz : cellZero p N) : ¬ cellD p := by
  rintro (h | h)
  · exact h (hz.1 [] (by simp))
  · exact h (hz.2 [] (by simp))

theorem zero_not_finiteA {p : Pair X} {N} (hz : cellZero p N) : ¬ finiteA N p := by
  rintro ⟨m, hm, ha⟩
  exact higher_not_first (vanishesBelow_mono (by omega) hz.2) ha.2.2

theorem zero_not_finiteB {p : Pair X} {N} (hz : cellZero p N) : ¬ finiteB N p := by
  rintro ⟨m, hm, hb⟩
  exact higher_not_first (vanishesBelow_mono (by omega) hz.2) hb.2.2

theorem zero_not_finiteC {p : Pair X} {N} (hz : cellZero p N) : ¬ finiteC N p := by
  rintro ⟨m, hm, hc⟩
  exact higher_not_first (vanishesBelow_mono (by omega) hz.1) hc.2.2

theorem nonzero_cells_cover {p : Pair X} {N} (h : ¬ cellZero p N) :
    finiteA N p ∨ finiteB N p ∨ finiteC N p ∨ cellD p := by
  rcases cells_cover p N with hZ | hD | ⟨m, hm, hA | hB | hC⟩
  · contradiction
  · exact Or.inr (Or.inr (Or.inr hD))
  · exact Or.inl ⟨m, hm, hA⟩
  · exact Or.inr (Or.inl ⟨m, hm, hB⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨m, hm, hC⟩))

theorem one_slot_degree_determined {a b : Character X} {m : ℕ}
    (h : ∀ w : List X, w.length ≤ m → a w = b w) (ha : firstDegree a m) :
    firstDegree b m := by
  refine ⟨fun w hw => ?_, ?_⟩
  · rw [← h w (by omega)]
    exact ha.1 w hw
  · obtain ⟨w, hw, hw'⟩ := ha.2
    exact ⟨w, hw, fun hb => hw' ((h w (by omega)).trans hb)⟩

theorem below_determined {a b : Character X} {m : ℕ}
    (h : ∀ w : List X, w.length < m → a w = b w) (ha : vanishesBelow a m) :
    vanishesBelow b m := fun w hw => (h w hw).symm.trans (ha w hw)

end Papers.LowTotalDegree.BCSHalting.EJKassabovCellPartition
