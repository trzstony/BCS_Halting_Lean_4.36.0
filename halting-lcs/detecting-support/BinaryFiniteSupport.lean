import BinaryCanonicalLaw
import Mathlib.Data.List.OfFn
import Mathlib.Tactic

/-! Finite seed multiplicities and finite dimensionality before imposing
the relators. This is a mathematical enumeration, not a native emitter. -/

noncomputable section

namespace HaltingLCS.DetectingSupport

open Finset
open scoped BigOperators

variable {Ω V : Type*} [Fintype Ω]

/-- Exact rational mass after summing collisions of seed outcomes. -/
def seedMass (s : Ω → V) (v : V) : ℚ := by
  classical
  exact ((univ.filter fun z => s z = v).card : ℚ) / Fintype.card Ω

theorem seedMass_nonneg (s : Ω → V) (v : V) : 0 ≤ seedMass s v := by
  classical
  unfold seedMass
  positivity

open Classical in
theorem seedMass_eq_expect (s : Ω → V) (v : V) :
    (seedMass s v : ℝ) = 𝔼 z : Ω, (if s z = v then 1 else 0 : ℝ) := by
  classical
  rw [Fintype.expect_eq_sum_div_card, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  simp [seedMass]

theorem seedMass_positive_iff (s : Ω → V) (v : V) :
    0 < seedMass s v ↔ v ∈ Set.range s := by
  classical
  have h (hv : ∃ x, s x = v) : 0 < Fintype.card Ω := by
    obtain ⟨x, _⟩ := hv
    exact Fintype.card_pos_iff.mpr ⟨x⟩
  rw [seedMass]
  constructor
  · intro hn
    by_contra hh
    have hx (z : Ω) : s z ≠ v := fun hz => hh ⟨z,hz⟩
    simp [hx] at hn
  · intro hv
    refine div_pos ?_ (by exact_mod_cast h hv)
    exact_mod_cast (Finset.card_pos.mpr (by
      obtain ⟨x,hx⟩ := hv
      exact ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩))

theorem seedMass_total [Fintype V] [Nonempty Ω] (s : Ω → V) :
    ∑ v, seedMass s v = 1 := by
  classical
  have h : (∑ v, (seedMass s v : ℝ)) = 1 := by
    simp_rw [seedMass_eq_expect, ← expect_sum_comm]
    have hx (z : Ω) : (∑ v : V, if s z = v then (1 : ℝ) else 0) = 1 := by simp
    simp only [hx, Fintype.expect_const]
  exact_mod_cast h

section Words
variable (A : Type*) [Finite A]

/-- The finite generating set for the coefficient space is indexed by
length and by its array of letters, all before taking the quotient. -/
theorem wordSet_finite (d : ℕ) : (wordSet A d).Finite := by
  classical
  let T := Σ n : Fin (d+1), Fin (n : ℕ) → A
  let word : T → BinaryAlgebra A := fun w => wordElement (List.ofFn w.2)
  have h : wordSet A d = Set.range word := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨⟨⟨w.length, by omega⟩, w.get⟩, ?_⟩
      simp [word, List.ofFn_get]
    · rintro ⟨w,rfl⟩
      exact ⟨List.ofFn w.2, by simpa only [List.length_ofFn] using Nat.le_of_lt_succ w.1.isLt, rfl⟩
  rw [h]
  exact Set.finite_range word

instance coefficient_finite_dimensional (d : ℕ) :
    FiniteDimensional (ZMod 2) (coefficients A d) :=
  FiniteDimensional.span_of_finite (ZMod 2) (wordSet_finite A d)

/-- Actual length-eight coefficient space has a positive-dimensional
basis (the empty word represents the nonzero algebra unit). -/
theorem coefficient_finrank_pos (d : ℕ) :
    0 < Module.finrank (ZMod 2) (coefficients A d) := by
  have h : (coefficientWord d ([] : List A) (by simp) : coefficients A d) ≠ 0 := by
    intro he
    have he' : wordElement ([] : List A) = 0 := congrArg Subtype.val he
    simp [wordElement] at he'
  let _ : Nontrivial (coefficients A d) := ⟨_, _, h⟩
  exact Module.finrank_pos

end Words

end HaltingLCS.DetectingSupport
