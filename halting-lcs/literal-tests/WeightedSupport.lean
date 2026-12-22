import FiveFamilies
import Mathlib.Tactic

set_option autoImplicit false

namespace HaltingLCS.LiteralTests

open scoped BigOperators

noncomputable section

variable {Ω V : Type} [Fintype Ω]

def supportedWeight (f : Ω → V) (μ : Ω → ℚ) (x : Set.range f) : ℚ := by
  classical
  exact ∑ z, if f z = x.val then μ z else 0

theorem supportedWeight_pos (f : Ω → V) (μ : Ω → ℚ) (h : ∀ z, 0 < μ z)
    (x : Set.range f) : 0 < supportedWeight f μ x := by
  classical
  rcases x with ⟨x, z, rfl⟩
  unfold supportedWeight
  apply Finset.sum_pos'
  · intro z' _
    split
    · exact (h z').le
    · exact le_rfl
  · exact ⟨z, Finset.mem_univ _, by simpa using h z⟩

local instance rangeFintype (f : Ω → V) : Fintype (Set.range f) := Fintype.ofFinite _

theorem supportedWeight_transport (f : Ω → V) (μ : Ω → ℚ) (g : V → ℚ) :
    (∑ x : Set.range f, supportedWeight f μ x * g x.val) = ∑ z, μ z * g (f z) := by
  classical
  unfold supportedWeight
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  have he (x : Set.range f) : (if f z = x.val then μ z else 0) * g x.val =
      if (⟨f z, z, rfl⟩ : Set.range f) = x then μ z * g x.val else 0 := by
    by_cases h : f z = x.val
    · simp only [h, ite_true]
    · simp only [h, ite_false, zero_mul, Subtype.ext_iff]
  simp only [he, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem supportedWeight_sum (f : Ω → V) (μ : Ω → ℚ) (h : ∑ z, μ z = 1) :
    (∑ x : Set.range f, supportedWeight f μ x) = 1 := by
  simpa only [mul_one] using (supportedWeight_transport f μ (fun _ => 1)).trans
    (by simpa only [mul_one] using h)

end

end HaltingLCS.LiteralTests
