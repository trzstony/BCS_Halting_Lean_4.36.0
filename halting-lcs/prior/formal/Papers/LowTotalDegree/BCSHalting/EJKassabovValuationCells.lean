module

public import Papers.LowTotalDegree.BCSHalting.EJKassabovDualOrder
import Mathlib.Tactic

/-! Kassabov's valuation cells A, B, C, D, phrased so membership
through a fixed cutoff N never requires any value beyond that cutoff.
The degree-level variable shear consumes one degree on the changed
coordinate, and the unchanged coordinate identifies the selector. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.EJKassabovValuationCells

open EJKassabovDualOrder

variable {X : Type*}

abbrev Pair (X : Type*) := Character X × Character X

def cellA (p : Pair X) (m : ℕ) : Prop :=
  0 < m ∧ vanishesBelow p.1 (m + 1) ∧ firstDegree p.2 m

def cellB (p : Pair X) (m : ℕ) : Prop :=
  0 < m ∧ firstDegree p.1 m ∧ firstDegree p.2 m

def cellC (p : Pair X) (m : ℕ) : Prop := cellA (p.2, p.1) m

def cellD (p : Pair X) : Prop := p.1 [] ≠ 0 ∨ p.2 [] ≠ 0

def cellZero (p : Pair X) (N : ℕ) : Prop :=
  vanishesBelow p.1 (N + 1) ∧ vanishesBelow p.2 (N + 1)

theorem firstDegree_zero_iff (a : Character X) : firstDegree a 0 ↔ a [] ≠ 0 := by
  change (vanishesBelow a 0 ∧ ∃ w : List X, w.length = 0 ∧ a w ≠ 0) ↔ _
  constructor
  · rintro ⟨_, w, hw, hn⟩
    rwa [List.length_eq_zero_iff.mp hw] at hn
  · exact fun h => ⟨fun _ hw => (Nat.not_lt_zero _ hw).elim, [], rfl, h⟩

theorem min_pair_cutoff (p : Pair X) (N : ℕ) (h : ¬ cellZero p N) :
    ∃ m ≤ N, vanishesBelow p.1 m ∧ vanishesBelow p.2 m ∧
      ∃ w : List X, w.length = m ∧ (p.1 w ≠ 0 ∨ p.2 w ≠ 0) := by
  classical
  have he : ∃ w : List X, w.length ≤ N ∧ (p.1 w ≠ 0 ∨ p.2 w ≠ 0) := by
    by_contra! hs
    apply h
    exact ⟨fun w hw => (hs w (by omega)).1, fun w hw => (hs w (by omega)).2⟩
  obtain ⟨w, hw, hpw⟩ := he
  let P : ℕ → Prop := fun m => ∃ w : List X, w.length = m ∧ (p.1 w ≠ 0 ∨ p.2 w ≠ 0)
  have hP : ∃ m, P m := ⟨w.length, w, rfl, hpw⟩
  refine ⟨Nat.find hP, (Nat.find_min' hP ⟨w, rfl, hpw⟩).trans hw, ?_, ?_, Nat.find_spec hP⟩
  · intro u hu
    by_contra ha
    exact Nat.find_min hP hu ⟨u, rfl, Or.inl ha⟩
  · intro u hu
    by_contra hb
    exact Nat.find_min hP hu ⟨u, rfl, Or.inr hb⟩

theorem cells_cover (p : Pair X) (N : ℕ) :
    cellZero p N ∨ cellD p ∨ ∃ m ≤ N, cellA p m ∨ cellB p m ∨ cellC p m := by
  classical
  by_cases hz : cellZero p N
  · exact Or.inl hz
  obtain ⟨m, hm, h₁, h₂, w, hw, hW⟩ := min_pair_cutoff p N hz
  by_cases h0 : m = 0
  · rw [List.length_eq_zero_iff.mp (hw.trans h0)] at hW
    exact Or.inr (Or.inl hW)
  refine Or.inr (Or.inr ⟨m, hm, ?_⟩)
  have hp : 0 < m := Nat.pos_of_ne_zero h0
  by_cases ha : ∃ w : List X, w.length = m ∧ p.1 w ≠ 0
  · by_cases hb : ∃ w : List X, w.length = m ∧ p.2 w ≠ 0
    · exact Or.inr (Or.inl ⟨hp, ⟨h₁, ha⟩, ⟨h₂, hb⟩⟩)
    · exact Or.inr (Or.inr ⟨hp, fun w' hw' => by
        by_cases hm' : w'.length < m
        · exact h₂ w' hm'
        · by_contra hc
          exact hb ⟨w', by omega, hc⟩, ⟨h₁, ha⟩⟩)
  · have hb : ∃ w : List X, w.length = m ∧ p.2 w ≠ 0 :=
      ⟨w, hw, hW.resolve_left (fun hc => ha ⟨w, hw, hc⟩)⟩
    exact Or.inl ⟨hp, fun w' hw' => by
      by_cases hm' : w'.length < m
      · exact h₁ w' hm'
      · by_contra hc
        exact ha ⟨w', by omega, hc⟩, ⟨h₂, hb⟩⟩

def unitShearFirst (p : Pair X) : Pair X := (p.1 + p.2, p.2)

theorem unitShear_A_to_B {p : Pair X} {m : ℕ} (h : cellA p m) :
    cellB (unitShearFirst p) m :=
  ⟨h.1, add_firstDegree_of_higher h.2.1 h.2.2, h.2.2⟩

theorem chosen_shear_AB_to_CD [Nonempty X] {p : Pair X} {m : ℕ}
    (h : cellA p (m + 1) ∨ cellB p (m + 1)) :
    cellD (shearFirst (chosenHead p.2 m) p) ∨
      cellC (shearFirst (chosenHead p.2 m) p) m := by
  have ha : vanishesBelow p.1 (m + 1) := by
    rcases h with ha | hb
    · exact fun w hw => ha.2.1 w (by omega)
    · exact hb.2.1.1
  have hb : firstDegree p.2 (m + 1) := h.elim (fun h => h.2.2) (fun h => h.2.2)
  have he := shear_chosen_firstDegree p m ha hb
  by_cases hm : m = 0
  · subst m
    exact Or.inl (Or.inl ((firstDegree_zero_iff _).1 he))
  · exact Or.inr ⟨Nat.pos_of_ne_zero hm, hb.1, he⟩

end Papers.LowTotalDegree.BCSHalting.EJKassabovValuationCells
