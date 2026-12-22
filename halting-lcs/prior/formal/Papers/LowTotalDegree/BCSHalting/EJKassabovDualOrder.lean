module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Data.Nat.Find
import Mathlib.Tactic

/-! The leading-degree step of Kassabov's relative movement argument
in characteristic two. Characters on the free additive word basis
are represented by their binary evaluations. No σ-additivity or
spectral resolution is asserted here. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.EJKassabovDualOrder

variable {X : Type*}

abbrev Character (X : Type*) := List X → ZMod 2

def vanishesBelow (a : Character X) (n : ℕ) : Prop :=
  ∀ w : List X, w.length < n → a w = 0

def firstDegree (a : Character X) (n : ℕ) : Prop :=
  vanishesBelow a n ∧ ∃ w : List X, w.length = n ∧ a w ≠ 0

theorem firstDegree_exists {a : Character X} (ha : a ≠ 0) : ∃ n, firstDegree a n := by
  classical
  have hn : ∃ n, ∃ w : List X, w.length = n ∧ a w ≠ 0 := by
    by_contra! h
    exact ha (funext fun w => h w.length w rfl)
  refine ⟨Nat.find hn, ?_, Nat.find_spec hn⟩
  intro w hw
  by_contra h
  exact (Nat.find_min hn hw) ⟨w, rfl, h⟩

theorem firstDegree_unique {a : Character X} {m n : ℕ}
    (hm : firstDegree a m) (hn : firstDegree a n) : m = n := by
  obtain ⟨w, hw, hw0⟩ := hm.2
  obtain ⟨v, hv, hv0⟩ := hn.2
  rcases lt_trichotomy m n with h | h | h
  · exact (hw0 (hn.1 w (hw ▸ h))).elim
  · exact h
  · exact (hv0 (hm.1 v (hv ▸ h))).elim

def leftShift (x : X) (a : Character X) : Character X := fun w => a (x :: w)

theorem some_shift_firstDegree {a : Character X} {n : ℕ}
    (ha : firstDegree a (n + 1)) :
    ∃ x : X, firstDegree (leftShift x a) n := by
  obtain ⟨w, hw, hw0⟩ := ha.2
  cases w with
  | nil => simp at hw
  | cons x w =>
    refine ⟨x, ?_, w, by simpa using hw, hw0⟩
    intro v hv
    apply ha.1
    simp only [List.length_cons]
    omega

theorem add_firstDegree_of_higher {a b : Character X} {n : ℕ}
    (ha : vanishesBelow a (n + 1)) (hb : firstDegree b n) : firstDegree (a + b) n := by
  refine ⟨?_, ?_⟩
  · intro v hv
    change a v + b v = 0
    rw [ha v (by omega), hb.1 v hv, add_zero]
  · obtain ⟨v, hv, hv0⟩ := hb.2
    refine ⟨v, hv, ?_⟩
    change a v + b v ≠ 0
    rwa [ha v (by omega), zero_add]

def shearFirst (x : X) (p : Character X × Character X) : Character X × Character X :=
  (p.1 + leftShift x p.2, p.2)

theorem shearFirst_involution (x : X) : Function.Involutive (shearFirst x) := by
  intro p
  apply Prod.ext
  · funext w
    change (p.1 w + p.2 (x :: w)) + p.2 (x :: w) = p.1 w
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · rfl

/-- Choose the variable from the unchanged coordinate, as is needed
for the disjoint-image part of the displacement argument. -/
def chosenHead [Nonempty X] (a : Character X) (n : ℕ) : X := by
  classical
  exact if h : ∃ x : X, firstDegree (leftShift x a) n then Classical.choose h
    else Classical.choice inferInstance

theorem chosenHead_correct [Nonempty X] {a : Character X} {n : ℕ}
    (ha : firstDegree a (n + 1)) :
    firstDegree (leftShift (chosenHead a n) a) n := by
  unfold chosenHead
  rw [dite_eq_left (some_shift_firstDegree ha)]
  exact Classical.choose_spec (some_shift_firstDegree ha)

theorem shear_chosen_firstDegree [Nonempty X] (p : Character X × Character X) (n : ℕ)
    (h₁ : vanishesBelow p.1 (n + 1)) (h₂ : firstDegree p.2 (n + 1)) :
    firstDegree (shearFirst (chosenHead p.2 n) p).1 n :=
  add_firstDegree_of_higher h₁ (chosenHead_correct h₂)

theorem chosen_shear_images_disjoint [Nonempty X] {p q : Character X × Character X}
    {m n : ℕ} (hp : firstDegree p.2 (m + 1)) (hq : firstDegree q.2 (n + 1))
    (he : shearFirst (chosenHead p.2 m) p = shearFirst (chosenHead q.2 n) q) :
    chosenHead p.2 m = chosenHead q.2 n ∧ p = q := by
  have hr' := congrArg (fun p : Character X × Character X => p.2) he
  have hr : p.2 = q.2 := hr'
  have hd := firstDegree_unique (hr ▸ hp) hq
  have hmn : m = n := by omega
  have hh : chosenHead p.2 m = chosenHead q.2 n := by rw [hr, hmn]
  rw [hh] at he
  exact ⟨hh, (shearFirst_involution _).injective he⟩

end Papers.LowTotalDegree.BCSHalting.EJKassabovDualOrder
