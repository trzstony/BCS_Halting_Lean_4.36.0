module

public import Papers.LowTotalDegree.BCSHalting.ALTClassProjection
public import Papers.LowTotalDegree.BCSHalting.ALTRectangleOrthogonality
import Mathlib.Tactic

/-! The trace test for the rank expectation reduces to a spanning family. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTClassProjectionBasis

open Matrix CenterRankExpectation CenterRankClassAlgebra ALTClassProjection
open ALTRectangleOrthogonality

variable {J I A : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
variable [Fintype A] (n r : J → ℕ) [∀ j, NeZero (r j)]
local notation "D" => Matrix (Σ j, Fin (n j) × Fin (r j)) (Σ j, Fin (n j) × Fin (r j)) ℂ
local notation "M" => Matrix I I ℂ

theorem eq_of_basis_trace (e : D ≃⋆ₐ[ℂ] M) (w : A → M)
    (hspan : ∀ Y ∈ rankAlgebra n r e, ∃ c : A → ℂ, Y = ∑ a, c a • w a)
    (X Z : M) (hZ : Z ∈ rankAlgebra n r e)
    (h : ∀ a, ((w a)ᴴ * (X - Z)).trace = 0) : ambient n r e X = Z := by
  apply ambient_eq_of_trace n r e X Z hZ
  intro Y hY
  obtain ⟨c, rfl⟩ := hspan Y hY
  simp only [trace_of_smul_sum_left, h, mul_zero, Finset.sum_const_zero]

theorem eq_single (e : D ≃⋆ₐ[ℂ] M) (w : A → M)
    (hspan : ∀ Y ∈ rankAlgebra n r e, ∃ c : A → ℂ, Y = ∑ a, c a • w a)
    (X : M) (b : A) (hW : w b ∈ rankAlgebra n r e)
    (hWne : ((w b)ᴴ * w b).trace ≠ 0)
    (hX : ∀ a, a ≠ b → ((w a)ᴴ * X).trace = 0)
    (horth : ∀ a, a ≠ b → ((w a)ᴴ * w b).trace = 0) :
    ambient n r e X = (((w b)ᴴ * X).trace / ((w b)ᴴ * w b).trace) • w b := by
  classical
  let c := ((w b)ᴴ * X).trace / ((w b)ᴴ * w b).trace
  apply eq_of_basis_trace n r e w hspan X (c • w b)
  · simpa only [Algebra.smul_def] using
      (rankAlgebra n r e).mul_mem ((rankAlgebra n r e).algebraMap_mem c) hW
  · intro a
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul]
    by_cases hab : a = b
    · subst a
      rw [show c * ((w b)ᴴ * w b).trace = ((w b)ᴴ * X).trace by
        exact div_mul_cancel₀ _ hWne, sub_self]
    · simp only [hX a hab, horth a hab, mul_zero, sub_zero]

theorem eq_rect_single {K : Type} (e : D ≃⋆ₐ[ℂ] M) (w : A → M)
    (hspan : ∀ Y ∈ rankAlgebra n r e, ∃ c : A → ℂ, Y = ∑ a, c a • w a)
    (P : K → M) (hH : ∀ i, (P i)ᴴ = P i)
    (hP : ∀ i j, i ≠ j → P i * P j = 0)
    (loc : A → K × K) (hL : ∀ a, P (loc a).1 * w a = w a)
    (hR : ∀ a, w a * P (loc a).2 = w a)
    (X : M) (b : A) (hW : w b ∈ rankAlgebra n r e)
    (hWne : ((w b)ᴴ * w b).trace ≠ 0)
    (hXl : P (loc b).1 * X = X) (hXr : X * P (loc b).2 = X)
    (hunique : ∀ a, a ≠ b → loc b ≠ loc a) :
    ambient n r e X = (((w b)ᴴ * X).trace / ((w b)ᴴ * w b).trace) • w b := by
  apply eq_single n r e w hspan X b hW hWne
  · intro a hab
    exact trace_of_distinct_rectangles P hH hP X (w a) _ _ _ _
      (hunique a hab) hXl hXr (hL a) (hR a)
  · intro a hab
    exact trace_of_distinct_rectangles P hH hP (w b) (w a) _ _ _ _
      (hunique a hab) (hL b) (hR b) (hL a) (hR a)

theorem eq_rect_zero {K : Type} (e : D ≃⋆ₐ[ℂ] M) (w : A → M)
    (hspan : ∀ Y ∈ rankAlgebra n r e, ∃ c : A → ℂ, Y = ∑ a, c a • w a)
    (P : K → M) (hH : ∀ i, (P i)ᴴ = P i)
    (hP : ∀ i j, i ≠ j → P i * P j = 0)
    (loc : A → K × K) (hL : ∀ a, P (loc a).1 * w a = w a)
    (hR : ∀ a, w a * P (loc a).2 = w a)
    (X : M) (i j : K) (hXl : P i * X = X) (hXr : X * P j = X)
    (hmissing : ∀ a, (i, j) ≠ loc a) : ambient n r e X = 0 := by
  apply eq_of_basis_trace n r e w hspan X 0 (rankAlgebra n r e).zero_mem
  intro a
  rw [sub_zero]
  exact trace_of_distinct_rectangles P hH hP X (w a) _ _ _ _
    (hmissing a) hXl hXr (hL a) (hR a)

end Papers.LowTotalDegree.BCSHalting.ALTClassProjectionBasis
