module

public import Papers.LowTotalDegree.BCSHalting.FixedWireLink
import Mathlib.Tactic

/-! Removing zero-probability rows preserves the exact game law; this
makes positivity of every emitted rational row weight literal. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.PositiveVerifierWire

open VerifierWireFormat
open scoped BigOperators

def support (L : List WireRow) : List WireRow := L.filter (fun r => decide (0 < r.mass))

theorem sum_map_support (L : List WireRow)
    (h : ∀ r ∈ L, 0 ≤ r.mass) (f : WireRow → ℚ)
    (hzero : ∀ r, r.mass = 0 → f r = 0) :
    ((support L).map f).sum = (L.map f).sum := by
  induction L with
  | nil => rfl
  | cons r t ih =>
    have ht : ∀ s ∈ t, 0 ≤ s.mass := fun s hs => h s (List.mem_cons_of_mem r hs)
    by_cases hr : 0 < r.mass
    · simp only [support, List.filter_cons, decide_eq_true hr, ↓reduceIte, List.map_cons,
        List.sum_cons]
      exact congrArg (f r + ·) (ih ht)
    · have hz : r.mass = 0 := le_antisymm (le_of_not_gt hr) (h r List.mem_cons_self)
      simpa only [support, List.filter_cons, decide_eq_false hr, Bool.false_eq_true,
        ↓reduceIte, List.map_cons, List.sum_cons, hzero _ hz, zero_add] using ih ht

theorem normalized (L : List WireRow)
    (h : ∀ r ∈ L, Function.Injective r.atSlot ∧ 0 ≤ r.mass)
    (hMass : (L.map WireRow.mass).sum = 1) :
    (∀ r ∈ support L, Function.Injective r.atSlot ∧ 0 < r.mass) ∧
      ((support L).map WireRow.mass).sum = 1 := by
  refine ⟨?_, (sum_map_support L (fun r hr => (h r hr).2) _ (fun _ hz => hz)).trans hMass⟩
  intro r hr
  have hs := List.mem_filter.mp hr
  exact ⟨(h r hs.1).1, of_decide_eq_true hs.2⟩

theorem wireWeight_eq (L : List WireRow) (h : ∀ r ∈ L, 0 ≤ r.mass)
    (e : EquationKey) (v : ℕ) :
    wireWeight (support L) e v = wireWeight L e v := by
  apply sum_map_support L h
  intro r hr
  simp only [hr, zero_div, ite_self, Finset.sum_const_zero]

end Papers.LowTotalDegree.BCSHalting.PositiveVerifierWire
