module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic

/-! Tensor-product grid interpolation for honest assignments in the
projection-game reduction. Repeated variable occurrences read the same
grid value; the interpolant has total degree at most m(h-1). -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPGrid

open Finset MvPolynomial
open scoped BigOperators

variable {F : Type} [Field F] {h m : ℕ}

def factor (e : Fin h → F) (x y : Fin h) (j : Fin m) : MvPolynomial (Fin m) F :=
  C ((e x - e y)⁻¹) * (X j - C (e y))

def basisAxis (e : Fin h → F) (x : Fin h) (j : Fin m) : MvPolynomial (Fin m) F :=
  ∏ y ∈ univ.erase x, factor e x y j

def basisGrid (e : Fin h → F) (x : Fin m → Fin h) : MvPolynomial (Fin m) F :=
  ∏ j, basisAxis e (x j) j

def interpolate (e : Fin h → F) (a : (Fin m → Fin h) → F) : MvPolynomial (Fin m) F :=
  ∑ x, C (a x) * basisGrid e x

theorem eval_basisAxis (e : Fin h → F) (he : Function.Injective e)
    (z : Fin m → Fin h) (x : Fin h) (j : Fin m) :
    eval (e ∘ z) (basisAxis e x j) = if z j = x then 1 else 0 := by
  rw [basisAxis, map_prod]
  split_ifs with hx
  · apply prod_eq_one
    intro y hy
    simp only [factor, map_mul, map_sub, eval_C, eval_X, Function.comp_apply, hx]
    exact inv_mul_cancel₀ (sub_ne_zero.mpr (fun hxy => (mem_erase.mp hy).1 (he hxy).symm))
  · apply prod_eq_zero (mem_erase.mpr ⟨hx, mem_univ _⟩)
    simp [factor]

theorem eval_basisGrid (e : Fin h → F) (he : Function.Injective e)
    (z x : Fin m → Fin h) :
    eval (e ∘ z) (basisGrid e x) = if z = x then 1 else 0 := by
  classical
  rw [basisGrid, map_prod]
  simp_rw [eval_basisAxis e he]
  split_ifs with hx
  · simp [hx]
  · have hj : ∃ j, z j ≠ x j := by
      by_contra! hn
      exact hx (funext hn)
    obtain ⟨j, hj⟩ := hj
    exact prod_eq_zero (mem_univ j) (ite_eq_right hj)

theorem eval_interpolate (e : Fin h → F) (he : Function.Injective e)
    (a : (Fin m → Fin h) → F) (z : Fin m → Fin h) :
    eval (e ∘ z) (interpolate e a) = a z := by
  classical
  rw [interpolate, map_sum]
  simp_rw [map_mul, eval_C, eval_basisGrid e he]
  rw [sum_eq_single_of_mem z (mem_univ _) (fun x _ hx => by simp [Ne.symm hx])]
  simp

theorem degree_factor_le (e : Fin h → F) (x y : Fin h) (j : Fin m) :
    (factor e x y j).totalDegree ≤ 1 := by
  unfold factor
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact (totalDegree_sub _ _).trans (by simp)

theorem degree_basisAxis_le (e : Fin h → F) (x : Fin h) (j : Fin m) :
    (basisAxis e x j).totalDegree ≤ h - 1 := by
  unfold basisAxis
  refine (totalDegree_finsetProd _ _).trans
    ((sum_le_sum fun y _ => degree_factor_le e x y j).trans ?_)
  simp [card_erase_of_mem (mem_univ x)]

theorem degree_basisGrid_le (e : Fin h → F) (x : Fin m → Fin h) :
    (basisGrid e x).totalDegree ≤ m * (h - 1) := by
  unfold basisGrid
  refine (totalDegree_finsetProd _ _).trans
    ((sum_le_sum fun j _ => degree_basisAxis_le e (x j) j).trans ?_)
  simp

theorem degree_interpolate_le (e : Fin h → F) (a : (Fin m → Fin h) → F) :
    (interpolate e a).totalDegree ≤ m * (h - 1) := by
  unfold interpolate
  apply totalDegree_finsetSum_le
  intro x _
  exact (totalDegree_mul _ _).trans (by simpa using degree_basisGrid_le e x)

/-- An assignment on the original variables extends to one honest
low-degree polynomial on the ambient field space. Unused grid points
are filled with zero. -/
theorem exists_honest_polynomial {V : Type} (e : Fin h → F) (he : Function.Injective e)
    (place : V ↪ (Fin m → Fin h)) (σ : V → Bool) (read : F → Bool)
    (hZero : read 0 = false) (hOne : read 1 = true) :
    ∃ P : MvPolynomial (Fin m) F, P.totalDegree ≤ m * (h - 1) ∧
      ∀ v, read (eval (e ∘ place v) P) = σ v := by
  let values := Function.extend place (fun v => if σ v then (1 : F) else 0) (fun _ => 0)
  refine ⟨interpolate e values, degree_interpolate_le e values, fun v => ?_⟩
  rw [eval_interpolate e he]
  dsimp only [values]
  rw [place.injective.extend_apply]
  cases σ v <;> simp [hZero, hOne]

end Papers.LowTotalDegree.ProjectionPCPGrid
