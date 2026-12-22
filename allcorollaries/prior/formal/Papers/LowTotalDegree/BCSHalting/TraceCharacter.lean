module

public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! The actual trace character of the manuscript's extension field. This
uses trace-form nondegeneracy from the pinned Mathlib, not a change of
the manuscript's question law. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.TraceCharacter

open Finset

noncomputable def bitSign (x : ZMod 2) : ℝ := if x = 0 then 1 else -1

theorem bitSign_add (x y : ZMod 2) :
    bitSign (x + y) = bitSign x * bitSign y := by
  have h (z : ZMod 2) : z = 0 ∨ z = 1 := by
    fin_cases z <;> first | exact Or.inl rfl | exact Or.inr rfl
  rcases h x with rfl | rfl <;> rcases h y with rfl | rfl <;>
    simp [bitSign, show (1 : ZMod 2) + 1 = 0 by decide]

variable {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]

noncomputable def sign (a x : F) : ℝ := bitSign (Algebra.trace (ZMod 2) F (a * x))

omit [Fintype F] in
theorem sign_add (a x y : F) : sign a (x + y) = sign a x * sign a y := by
  simp only [sign, mul_add, map_add, bitSign_add]

theorem sum_sign [DecidableEq F] (a : F) :
    ∑ x, sign a x = if a = 0 then (Fintype.card F : ℝ) else 0 := by
  classical
  by_cases ha : a = 0
  · simp [ha, sign, bitSign]
  · have hn := (traceForm_nondegenerate (ZMod 2) F).1 a
    have hex : ∃ x : F, Algebra.trace (ZMod 2) F (a * x) ≠ 0 := by
      by_contra! hz
      exact ha (hn (by simpa only [Algebra.traceForm_apply] using hz))
    obtain ⟨b, hb⟩ := hex
    have hs : sign a b = -1 := by simp [sign, bitSign, hb]
    have hshift := Equiv.sum_comp (Equiv.addRight b) (sign a)
    simp only [Equiv.coe_addRight, sign_add, hs, mul_neg, mul_one, sum_neg_distrib] at hshift
    simp only [ha, ite_false]
    linarith only [hshift]

omit [Fintype F] in
/-- The product of two trace characters is the character of their sum.
Keep the field-dependent trace pairing, including when the absolute
trace of one happens to vanish. -/
theorem sign_mul (a b x : F) : sign a x * sign b x = sign (a + b) x := by
  simp only [sign, add_mul, map_add, bitSign_add]

theorem sum_sign_mul [DecidableEq F] (a b : F) :
    ∑ x, sign a x * sign b x = if a + b = 0 then (Fintype.card F : ℝ) else 0 := by
  simp only [sign_mul, sum_sign]

end Papers.LowTotalDegree.BCSHalting.TraceCharacter
