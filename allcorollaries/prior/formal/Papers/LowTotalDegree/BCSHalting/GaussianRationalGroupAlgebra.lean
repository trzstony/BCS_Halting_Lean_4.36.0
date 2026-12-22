module

public import Papers.LowTotalDegree.BCSHalting.ComplexGroupAlgebraStar
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Tactic

/-! Gaussian-rational coefficients and their faithful embedding in the
complex group algebra. Density is ordinary complex density, later used
only for finitely many coefficient coordinates. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.GaussianRationalGroupAlgebra

open ComplexGroupAlgebraStar MonoidAlgebra
open scoped ComplexGroupAlgebraStar BigOperators

abbrev Gaussian := QuadraticAlgebra ℚ (-1) 0

def embed : Gaussian →ₐ[ℚ] ℂ :=
  QuadraticAlgebra.lift ⟨Complex.I, by simp [Complex.I_mul_I]⟩

theorem embed_eq (z : Gaussian) : embed z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := by
  change z.re • (1 : ℂ) + z.im • Complex.I = _
  rw [Algebra.smul_def, Algebra.smul_def]
  simp

@[simp] theorem embed_re (z : Gaussian) : (embed z).re = (z.re : ℝ) := by
  rw [embed_eq]
  simp [Complex.add_re, Complex.mul_re]

@[simp] theorem embed_im (z : Gaussian) : (embed z).im = (z.im : ℝ) := by
  rw [embed_eq]
  simp [Complex.add_im, Complex.mul_im]

theorem embed_injective : Function.Injective embed := by
  intro x y h
  apply QuadraticAlgebra.ext
  · exact_mod_cast (show (x.re : ℝ) = (y.re : ℝ) by rw [← embed_re, ← embed_re, h])
  · exact_mod_cast (show (x.im : ℝ) = (y.im : ℝ) by rw [← embed_im, ← embed_im, h])

@[simp] theorem embed_star (z : Gaussian) : embed (star z) = star (embed z) := by
  apply Complex.ext <;> simp

@[simp] theorem embed_q (r : ℚ) : embed (algebraMap ℚ Gaussian r) = (r : ℂ) := by
  rw [AlgHom.commutes]
  rfl

theorem embed_norm_sq (z : Gaussian) : ‖embed z‖ ^ 2 = (z.norm : ℝ) := by
  rw [Complex.sq_norm, Complex.normSq_apply, embed_re, embed_im, QuadraticAlgebra.norm_def]
  push_cast
  ring

theorem dense_embed : DenseRange embed := by
  apply Metric.denseRange_iff.mpr
  intro z ε hε
  obtain ⟨a, ha, ha'⟩ := exists_rat_btwn
    (show z.re - ε / 3 < z.re + ε / 3 by linarith)
  obtain ⟨b, hb, hb'⟩ := exists_rat_btwn
    (show z.im - ε / 3 < z.im + ε / 3 by linarith)
  refine ⟨⟨a, b⟩, ?_⟩
  rw [dist_eq_norm]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans_lt
  simp only [Complex.sub_re, Complex.sub_im, embed_re, embed_im]
  have h₁ : |z.re - (a : ℝ)| < ε / 3 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have h₂ : |z.im - (b : ℝ)| < ε / 3 := abs_lt.mpr ⟨by linarith, by linarith⟩
  linarith

variable {G : Type} [Group G]

abbrev QAlg (G : Type) := MonoidAlgebra Gaussian G

def embedAlg : QAlg G →+* Alg G := mapRingHom G embed.toRingHom

@[simp] theorem embedAlg_coeff (p : QAlg G) (g : G) :
    (embedAlg p).coeff g = embed (p.coeff g) := rfl

theorem embedAlg_injective : Function.Injective (embedAlg (G := G)) := by
  intro x y h
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro g
  apply embed_injective
  exact congrArg (fun z : Alg G => z.coeff g) h

/-- Exact coefficientwise Gaussian rationality. -/
def Rational (x : Alg G) : Prop := x ∈ (embedAlg (G := G)).range

theorem rational_iff_coeff (x : Alg G) :
    Rational x ↔ ∀ g, ∃ q : Gaussian, embed q = x.coeff g := by
  constructor
  · rintro ⟨y, rfl⟩ g
    exact ⟨y.coeff g, rfl⟩
  · intro hx
    classical
    choose c hc using hx
    refine ⟨∑ g ∈ x.coeff.support, MonoidAlgebra.single g (c g), ?_⟩
    rw [map_sum]
    have he (g : G) : embedAlg (MonoidAlgebra.single g (c g)) =
        MonoidAlgebra.single g (x.coeff g) := by
      apply MonoidAlgebra.ext
      apply Finsupp.ext
      intro k
      rw [embedAlg_coeff, coeff_single, coeff_single, Finsupp.single_apply, Finsupp.single_apply]
      by_cases h : g = k <;> simp [h, hc]
    simp_rw [he]
    exact MonoidAlgebra.sum_coeff_single x

theorem Rational.star {x : Alg G} (hx : Rational x) : Rational (star x) := by
  apply (rational_iff_coeff _).mpr
  intro g
  obtain ⟨q, hq⟩ := (rational_iff_coeff x).mp hx g⁻¹
  exact ⟨Star.star q, by rw [embed_star, hq, star_coeff]⟩

theorem rational_one : Rational (1 : Alg G) := (embedAlg (G := G)).range.one_mem
theorem Rational.add {x y : Alg G} (hx : Rational x) (hy : Rational y) :
    Rational (x + y) := (embedAlg (G := G)).range.add_mem hx hy
theorem Rational.sub {x y : Alg G} (hx : Rational x) (hy : Rational y) :
    Rational (x - y) := (embedAlg (G := G)).range.sub_mem hx hy
theorem Rational.mul {x y : Alg G} (hx : Rational x) (hy : Rational y) :
    Rational (x * y) := (embedAlg (G := G)).range.mul_mem hx hy

theorem Rational.sum {J : Type} (s : Finset J) (f : J → Alg G)
    (h : ∀ j ∈ s, Rational (f j)) : Rational (∑ j ∈ s, f j) :=
  (embedAlg (G := G)).range.sum_mem h

theorem rational_smul_ofGroup (r : Gaussian) (g : G) : Rational (embed r • ofGroup g) := by
  classical
  refine ⟨single g r, ?_⟩
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro k
  change (embedAlg (single g r)).coeff k = (embed r • MonoidAlgebra.of ℂ G g).coeff k
  rw [embedAlg_coeff, smul_of, coeff_single, coeff_single, Finsupp.single_apply,
    Finsupp.single_apply]
  by_cases h : g = k <;> simp [h]

theorem Rational.smul_rat (r : ℚ) {x : Alg G} (hx : Rational x) : Rational ((r : ℝ) • x) := by
  have he : Rational (((r : ℂ) : ℂ) • (1 : Alg G)) := by
    have h := rational_smul_ofGroup (G := G) (algebraMap ℚ Gaussian r) 1
    simpa only [embed_q, map_one] using h
  change Rational ((r : ℂ) • x)
  have hh := he.mul hx
  rwa [smul_mul_assoc, one_mul] at hh

end Papers.LowTotalDegree.BCSHalting.GaussianRationalGroupAlgebra
