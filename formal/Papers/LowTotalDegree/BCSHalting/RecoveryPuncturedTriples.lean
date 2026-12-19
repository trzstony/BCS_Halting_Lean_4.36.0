module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic

/-! The punctured binary triples form a unique-block design. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.RecoveryPuncturedTriples

open Finset

variable {A : Type*} [AddCommGroup A] [DecidableEq A]

def triple (a b : A) : Finset A := {a, b, a + b}

theorem card_triple {a b : A} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    (triple a b).card = 3 := by
  have h₁ : a ≠ a+b := by
    intro h
    exact hb (add_left_cancel (show a + b = a + 0 by simpa using h.symm))
  have h₂ : b ≠ a+b := by
    intro h
    exact ha (add_right_cancel (show a + b = 0 + b by simpa using h.symm))
  rw [triple, card_insert_of_notMem (by simp [hab, h₁]),
    card_insert_of_notMem (by simp [h₂]), card_singleton]

theorem triple_ne_zero (hexp : ∀ x : A, x + x = 0)
    {a b : A} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    ∀ z ∈ triple a b, z ≠ 0 := by
  intro z hz
  simp only [triple, mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl | rfl
  · exact ha
  · exact hb
  · intro h
    exact hab (add_right_cancel (h.trans (hexp b).symm))

theorem triple_pair_unique (hexp : ∀ x : A, x + x = 0)
    {a b x y : A} (hx : x ∈ triple a b) (hy : y ∈ triple a b) (hxy : x ≠ y) :
    triple x y = triple a b := by
  have hc : a + (a+b) = b := by rw [← add_assoc, hexp, zero_add]
  have hd : b + (a+b) = a := by rw [add_left_comm, hexp, add_zero]
  simp only [triple, mem_insert, mem_singleton] at hx hy
  have hc' := (add_comm (a+b) a).trans hc
  have hd' := (add_comm (a+b) b).trans hd
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
    rw [hx, hy] at hxy ⊢
  all_goals
    first
    | exact (hxy rfl).elim
    | ext z
      simp only [triple, mem_insert, mem_singleton, hc, hd, hc', hd', add_comm b a]
      tauto

end Papers.LowTotalDegree.BCSHalting.RecoveryPuncturedTriples
