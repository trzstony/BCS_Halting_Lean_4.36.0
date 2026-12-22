module

public import Papers.LowTotalDegree.BCSHalting.PeriodicWang
import Mathlib.Tactic

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.Wang
set_option linter.style.whitespace false

/-- A positive axis period as used by the reduction to a finite torus. -/
def HorizontalPeriod {I : Type*} (f : ℤ → ℤ → I) (n : ℕ) : Prop :=
  ∀ x y, f (x + (n : ℤ)) y = f x y

theorem period_even_of_phase_flip {I : Type*} (f : ℤ → ℤ → I)
    (phase : I → Bool) (flip : ∀ x y, phase (f (x + 1) y) = !(phase (f x y)))
    (n : ℕ) (hn : HorizontalPeriod f n) : n % 2 = 0 := by
  have h (k : ℕ) : ∀ x y, phase (f (x + (k : ℤ)) y) =
      if k % 2 = 0 then phase (f x y) else !(phase (f x y)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro x y
      rw [show x + ((k + 1 : ℕ) : ℤ) = (x + (k : ℤ)) + 1 by omega, flip, ih]
      by_cases hk : k % 2 = 0
      · have hn' : (k + 1) % 2 ≠ 0 := by omega
        simp [hk, hn']
      · have hn' : (k + 1) % 2 = 0 := by omega
        simp [hk, hn']
  have h0 := h n 0 0
  rw [hn] at h0
  by_contra hn'
  rw [ite_eq_right hn'] at h0
  generalize phase (f 0 0) = b at h0
  cases b <;> simp at h0

/-- The two diagonally opposite children suffice to read the parent.
Offsets are arbitrary; changing the origin of a parent does not alter
the period descent argument. -/
theorem half_period_of_child_recovery {I : Type*} (f p : ℤ → ℤ → I)
    (children : I → I × I) (hchildren : Function.Injective children)
    (a b : ℤ)
    (hp : ∀ x y,
      children (p x y) = (f (a + 2*x) (b + 2*y), f (a + 2*x+1) (b + 2*y+1)))
    (n : ℕ) (hf : HorizontalPeriod f (2*n)) : HorizontalPeriod p n := by
  intro x y
  apply hchildren
  rw [hp, hp]
  have h₁ : a + 2 * (x + (n : ℤ)) = (a + 2*x) + ((2*n : ℕ) : ℤ) := by omega
  have h₂ : a + 2 * (x + (n : ℤ)) + 1 = (a + 2*x + 1) + ((2*n : ℕ) : ℤ) := by omega
  rw [h₂, h₁, hf, hf]

/-- An unblocked hierarchy with a visible alternating phase and a
recognizable substitution cannot have a positive axial period.
This is a scaffold lemma; it does not certify halt-triggered blocking. -/
theorem no_horizontal_period_of_hierarchy {I : Type*}
    (valid : (ℤ → ℤ → I) → Prop) (phase : I → Bool)
    (flip : ∀ f, valid f → ∀ x y, phase (f (x+1) y) = !(phase (f x y)))
    (children : I → I × I) (hchildren : Function.Injective children)
    (parent : ∀ f, valid f → ∃ p a b, valid p ∧ ∀ x y,
      children (p x y) = (f (a+2*x) (b+2*y), f (a+2*x+1) (b+2*y+1)))
    (f : ℤ → ℤ → I) (hf : valid f) (n : ℕ) (hn : 0 < n) :
    ¬ HorizontalPeriod f n := by
  induction n using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    intro hperiod
    have he := period_even_of_phase_flip f phase (flip f hf) n hperiod
    have htwo : n = 2 * (n/2) := by omega
    have hperiod' : HorizontalPeriod f (2 * (n/2)) := htwo ▸ hperiod
    obtain ⟨p, a, b, hvalid, hp⟩ := parent f hf
    exact ih (n/2) (by omega) p hvalid (by omega)
      (half_period_of_child_recovery f p children hchildren a b hp _ hperiod')

end Papers.LowTotalDegree.BCSHalting.Wang
