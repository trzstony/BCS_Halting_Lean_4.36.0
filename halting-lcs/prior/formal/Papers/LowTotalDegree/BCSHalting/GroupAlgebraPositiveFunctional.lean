module

public import Papers.LowTotalDegree.BCSHalting.GroupAlgebraSOSSeparation
import Mathlib.Tactic

/-! Complexify a real positive linear functional on the Hermitian part
of the actual complex group algebra. The resulting state is positive on
every star square and Hilbert-space GNS needs no C*-algebra completion. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.GroupAlgebraPositiveFunctional

open ComplexGroupAlgebraStar GroupAlgebraSOSOrderUnit GroupAlgebraSOSSeparation
open scoped ComplexGroupAlgebraStar

variable {G : Type} [Group G]

abbrev P : Alg G →ₗ[ℝ] Hermitian G := selfAdjointPart ℝ

private theorem part_star (x : Alg G) : P (star x) = P x := by
  apply Subtype.ext
  change (⅟(2 : ℝ)) • (star x + star (star x)) = (⅟(2 : ℝ)) • (x + star x)
  rw [star_star, add_comm]

private theorem part_I_star (x : Alg G) : P (Complex.I • star x) = -P (Complex.I • x) := by
  have he : Complex.I • star x = -star (Complex.I • x) := by
    rw [star_smul, Complex.star_def, Complex.conj_I, neg_smul, neg_neg]
  rw [he, map_neg, part_star]

private theorem part_self (x : Hermitian G) : P x.val = x :=
  x.prop.selfAdjointPart_apply ℝ

private theorem part_I_self (x : Hermitian G) : P (Complex.I • x.val) = 0 := by
  apply Subtype.ext
  change (⅟(2 : ℝ)) • (Complex.I • x.val + star (Complex.I • x.val)) = 0
  rw [star_smul, x.prop, Complex.star_def, Complex.conj_I, neg_smul, add_neg_cancel, smul_zero]

def extendReal (f : Hermitian G →ₗ[ℝ] ℝ) : Alg G →ₗ[ℝ] ℂ where
  toFun x := (f (P x) : ℂ) - Complex.I * (f (P (Complex.I • x)) : ℂ)
  map_add' x y := by
    simp [smul_add, map_add, Complex.ofReal_add, mul_add]
    ring
  map_smul' r x := by
    change (f (P (r • x)) : ℂ) - Complex.I * (f (P (Complex.I • (r • x))) : ℂ) =
      r • ((f (P x) : ℂ) - Complex.I * (f (P (Complex.I • x)) : ℂ))
    rw [smul_comm Complex.I r, P.map_smul, P.map_smul, f.map_smul, f.map_smul]
    simp [smul_eq_mul, Complex.real_smul]
    ring

theorem extendReal_I (f : Hermitian G →ₗ[ℝ] ℝ) (x : Alg G) :
    extendReal f (Complex.I • x) = Complex.I * extendReal f x := by
  change (f (P (Complex.I • x)) : ℂ) - Complex.I *
    (f (P (Complex.I • (Complex.I • x))) : ℂ) =
      Complex.I * ((f (P x) : ℂ) - Complex.I * (f (P (Complex.I • x)) : ℂ))
  rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, map_neg, Complex.ofReal_neg]
  rw [mul_sub, ← mul_assoc, Complex.I_mul_I, neg_one_mul]
  ring

def complexify (f : Hermitian G →ₗ[ℝ] ℝ) : Alg G →ₗ[ℂ] ℂ where
  toFun := extendReal f
  map_add' := (extendReal f).map_add
  map_smul' c x := by
    change extendReal f (c • x) = c * extendReal f x
    rw [← Complex.re_add_im c, add_smul, map_add, mul_smul]
    change extendReal f (c.re • x) + extendReal f (c.im • (Complex.I • x)) = _
    rw [map_smul, map_smul, extendReal_I]
    change (c.re : ℂ) * extendReal f x + (c.im : ℂ) * (Complex.I * extendReal f x) =
      ((c.re : ℂ) + (c.im : ℂ) * Complex.I) * extendReal f x
    ring

theorem complexify_star (f : Hermitian G →ₗ[ℝ] ℝ) (x : Alg G) :
    complexify f (star x) = star (complexify f x) := by
  change (f (P (star x)) : ℂ) - Complex.I * (f (P (Complex.I • star x)) : ℂ) =
    star ((f (P x) : ℂ) - Complex.I * (f (P (Complex.I • x)) : ℂ))
  rw [part_star, part_I_star, map_neg, Complex.ofReal_neg, star_sub, star_mul]
  simp [Complex.conj_ofReal, Complex.conj_I]
  ring

theorem complexify_hermitian (f : Hermitian G →ₗ[ℝ] ℝ) (x : Hermitian G) :
    complexify f x.val = (f x : ℂ) := by
  change (f (P x.val) : ℂ) - Complex.I * (f (P (Complex.I • x.val)) : ℂ) = _
  rw [part_self, part_I_self, map_zero, Complex.ofReal_zero, mul_zero, sub_zero]

/-- Positive normalized linear functional on the algebra of finite formal
group sums, prior to completing its GNS space. -/
structure State (G : Type) [Group G] where
  expectation : Alg G →ₗ[ℂ] ℂ
  respectsStar (x : Alg G) : expectation (star x) = star (expectation x)
  positive (x : Alg G) : 0 ≤ (expectation (gram x)).re
  normalized : expectation 1 = 1

def stateOfSeparator (f : Hermitian G →ₗ[ℝ] ℝ) (hf : f identity = 1)
    (hp : ∀ a ∈ cone, 0 ≤ f a) : State G where
  expectation := complexify f
  respectsStar := complexify_star f
  positive x := by
    let q : Hermitian G := ⟨gram x, by
      change star (gram x) = gram x
      rw [gram, star_mul, star_star]⟩
    change 0 ≤ (complexify f q.val).re
    rw [complexify_hermitian, Complex.ofReal_re]
    exact hp q (square x (Set.subset_univ _))
  normalized := by
    change (complexify f) (identity : Hermitian G).val = 1
    rw [complexify_hermitian, hf, Complex.ofReal_one]

theorem candidate_state {J : Type} [Fintype J]
    (s : J → G) (g : G) (C β : ℝ) (hβ : 0 ≤ β) (h : ¬ IsSOS (candidate s g C β).val) :
    ∃ φ : State G, φ.expectation (candidate s g C β).val = 0 := by
  obtain ⟨f, hf, hfC, hp⟩ := candidate_separator s g C β hβ h
  exact ⟨stateOfSeparator f hf hp, by
    change complexify f (candidate s g C β).val = 0
    rw [complexify_hermitian, hfC, Complex.ofReal_zero]⟩

end Papers.LowTotalDegree.BCSHalting.GroupAlgebraPositiveFunctional
