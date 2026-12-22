/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.Polynomial.Bivariate
public import CslibFrontier.Foundations.LinearAlgebra.KernelVector
public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.Algebra.Polynomial.Roots
import CslibFrontier.Foundations.Algebra.BigOperators.Fin
import Papers.LowTotalDegree.FSBackportNatDegree
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

namespace Cslib.Code.Sudan

open Finset Polynomial Cslib.LinearAlgebra
open scoped Polynomial.Bivariate

variable {F ι : Type*} [Field F]

/-! Rectangular vanishing locator from the upstream Sudan interpolation proof. -/

/-- The bivariate polynomial with coefficient `c m` at `X ^ m.1 * Y ^ m.2` for `m ∈ M`. -/
noncomputable def bivariateOf (M : Finset (ℕ × ℕ)) (c : ℕ × ℕ → F) : F[X][Y] :=
  ∑ m ∈ M, monomial m.2 (monomial m.1 (c m))

/-- The coefficient of `X ^ a * Y ^ b` in `bivariateOf M c` is `c (a, b)` when `(a, b) ∈ M`, and
zero otherwise. -/
@[simp]
theorem coeff_coeff_bivariateOf (M : Finset (ℕ × ℕ)) (c : ℕ × ℕ → F) (a b : ℕ) :
    ((bivariateOf M c).coeff b).coeff a = if (a, b) ∈ M then c (a, b) else 0 := by
  classical
  simp only [bivariateOf, finsetSum_coeff]
  rw [Finset.sum_congr rfl fun m _ => (?_ :
    ((monomial m.2 (monomial m.1 (c m))).coeff b).coeff a = if (a, b) = m then c m else 0)]
  · exact Finset.sum_ite_eq M (a, b) c
  · obtain ⟨a', b'⟩ := m
    rcases eq_or_ne b' b with rfl | hb
    · rcases eq_or_ne a' a with rfl | ha
      · simp [coeff_monomial]
      · simp [coeff_monomial, ha.symm]
    · simp [coeff_monomial, hb.symm]

/-- The value of `bivariateOf M c` at `(x, y)` is `∑ m ∈ M, c m * x ^ m.1 * y ^ m.2`. -/
theorem evalEval_bivariateOf (M : Finset (ℕ × ℕ)) (c : ℕ × ℕ → F) (x y : F) :
    (bivariateOf M c).evalEval x y = ∑ m ∈ M, c m * x ^ m.1 * y ^ m.2 := by
  simp only [bivariateOf, evalEval_finsetSum]
  refine sum_congr rfl fun m _ => ?_
  simp [evalEval, eval_monomial, mul_assoc]


variable {κ : Type*} [Fintype κ]

private theorem exists_ne_zero_map_eq_zero_of_card_lt {m n : Type*} [Fintype m] [Fintype n]
    (f : (n → F) →ₗ[F] (m → F)) (h : Fintype.card m < Fintype.card n) :
    ∃ v : n → F, v ≠ 0 ∧ f v = 0 := by
  by_contra! hall
  have hinj : Function.Injective f := (injective_iff_map_eq_zero f).2 fun v hv =>
    by_contra fun hv0 => hall v hv0 hv
  have hh := LinearMap.finrank_le_finrank_of_injective hinj
  exact h.not_ge (by simpa [Module.finrank_pi_fintype] using hh)

private theorem exists_bivariateOf_eq_zero (M : Finset (ℕ × ℕ))
    (entry : κ → ℕ × ℕ → F) (hn : Fintype.card κ < #M) :
    ∃ c : ℕ × ℕ → F, bivariateOf M c ≠ 0 ∧ ∀ k, ∑ m ∈ M, c m * entry k m = 0 := by
  classical
  let A : Matrix κ M F := Matrix.of fun k col => entry k (col : ℕ × ℕ)
  obtain ⟨c, hc0, hc⟩ := exists_ne_zero_map_eq_zero_of_card_lt A.mulVecLin
    (by rwa [Fintype.card_coe])
  obtain ⟨col₀, hcol₀⟩ := Function.ne_iff.1 hc0
  let c' : ℕ × ℕ → F := fun m' => if h : m' ∈ M then c ⟨m', h⟩ else 0
  refine ⟨c', fun h => hcol₀ ?_, fun k => ?_⟩
  · have := coeff_coeff_bivariateOf M c' (col₀ : ℕ × ℕ).1 (col₀ : ℕ × ℕ).2
    rw [h] at this
    simpa [c', col₀.property] using this.symm
  · rw [← sum_attach]
    have hrow := congrFun hc k
    simpa [A, c', Matrix.mulVec, dotProduct, mul_comm] using hrow

/-- Fewer than `a * b` point constraints admit a nonzero vanishing polynomial with `X` degree
below `a` and `Y` degree below `b`. Use the rectangular set of `a * b` monomials. -/
theorem _root_.Polynomial.Bivariate.exists_ne_zero_evalEval_eq_zero_of_card_lt
    (points : Finset (F × F)) {a b : ℕ} (hcard : points.card < a * b) :
    ∃ E : F[X][Y], E ≠ 0 ∧ (∀ j, (E.coeff j).degree < a) ∧ E.degree < b ∧
      ∀ z ∈ points, E.evalEval z.1 z.2 = 0 := by
  classical
  let M := range a ×ˢ range b
  obtain ⟨c, hc, hzero⟩ := exists_bivariateOf_eq_zero M
    (fun z : points => fun m => z.val.1 ^ m.1 * z.val.2 ^ m.2)
    (by simpa only [Fintype.card_coe, M, card_product, card_range] using hcard)
  refine ⟨bivariateOf M c, hc, ?_, ?_, ?_⟩
  · intro j
    apply (degree_lt_iff_coeff_zero _ a).2
    intro i hi
    rw [coeff_coeff_bivariateOf, ite_eq_right]
    exact fun hm => (mem_range.1 (mem_product.1 hm).1).not_ge hi
  · apply (degree_lt_iff_coeff_zero _ b).2
    intro j hj
    ext i
    rw [coeff_zero, coeff_coeff_bivariateOf, ite_eq_right]
    exact fun hm => (mem_range.1 (mem_product.1 hm).2).not_ge hj
  · intro z hz
    rw [evalEval_bivariateOf]
    simpa only [mul_assoc] using hzero ⟨z, hz⟩


end Cslib.Code.Sudan
