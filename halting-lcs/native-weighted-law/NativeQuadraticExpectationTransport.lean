import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Rat.Cast.Order

/-! Extension of finite exact rational weighted-word laws to arbitrary
real costs, with no assumptions on the cardinality or duplications of words. -/
set_option autoImplicit false
open scoped BigOperators
namespace HaltingLCS.NativeQuadraticExpectationTransport

theorem real_expect {I J Z : Type} [Fintype I] [Fintype J]
    (f : I → Z) (g : J → Z) (p : I → ℚ) (q : J → ℚ)
    (h : ∀ c : Z → ℚ, (∑ i, p i * c (f i)) = ∑ j, q j * c (g j))
    (c : Z → ℝ) :
    (∑ i, (p i : ℝ) * c (f i)) = ∑ j, (q j : ℝ) * c (g j) := by
  classical
  let S : Finset Z := Finset.univ.image f ∪ Finset.univ.image g
  have hf (i : I) : f i ∈ S := Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
  have hg (j : J) : g j ∈ S := Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩))
  have hm (z : Z) : (∑ i, (p i : ℝ) * (if f i = z then 1 else 0)) =
      ∑ j, (q j : ℝ) * (if g j = z then 1 else 0) := by
    have hh := congrArg (fun x : ℚ => (x : ℝ)) (h (fun x => if x = z then 1 else 0))
    simp only [Rat.cast_sum,Rat.cast_mul, apply_ite,Rat.cast_one,Rat.cast_zero] at hh
    simpa only [ apply_ite,Rat.cast_one,Rat.cast_zero] using hh
  calc
    _ = ∑ i, ∑ z ∈ S, (p i : ℝ) * (if f i = z then 1 else 0) * c z := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single (f i)]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · exact fun hn => (hn (hf i)).elim
    _ = ∑ z ∈ S, (∑ i, (p i : ℝ) * (if f i = z then 1 else 0)) * c z := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = ∑ z ∈ S, (∑ j, (q j : ℝ) * (if g j = z then 1 else 0)) * c z := by
      simp only [hm]
    _ = ∑ j, ∑ z ∈ S, (q j : ℝ) * (if g j = z then 1 else 0) * c z := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_eq_single (g j)]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · exact fun hn => (hn (hg j)).elim

#print axioms real_expect
end HaltingLCS.NativeQuadraticExpectationTransport
