module

public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Algebra.Star.Module
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! The actual involution on the complex group algebra: conjugate finite
coefficients and transport them along group inversion. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.ComplexGroupAlgebraStar

open MonoidAlgebra

variable {G : Type} [Group G]

abbrev Alg (G : Type) := MonoidAlgebra ℂ G

noncomputable def involution (x : Alg G) : Alg G :=
  ofCoeff (Finsupp.mapRange star (star_zero ℂ) ((Finsupp.domCongr (Equiv.inv G)) x.coeff))

@[simp] theorem involution_coeff (x : Alg G) (g : G) :
    (involution x).coeff g = star (x.coeff g⁻¹) := by
  rw [involution, coeff_ofCoeff, Finsupp.mapRange_apply, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_apply]
  rfl

@[simp] theorem involution_add (x y : Alg G) :
    involution (x + y) = involution x + involution y := by
  apply MonoidAlgebra.ext
  ext g
  simp

@[simp] theorem involution_involution (x : Alg G) : involution (involution x) = x := by
  apply MonoidAlgebra.ext
  ext g
  simp

@[simp] theorem involution_smul (c : ℂ) (x : Alg G) :
    involution (c • x) = star c • involution x := by
  apply MonoidAlgebra.ext
  ext g
  simp

@[simp] theorem involution_smul_real (c : ℝ) (x : Alg G) :
    involution (c • x) = c • involution x := by
  apply MonoidAlgebra.ext
  ext g
  simp

@[simp] theorem involution_single (g : G) (c : ℂ) :
    involution (single g c) = single g⁻¹ (star c) := by
  classical
  apply MonoidAlgebra.ext
  ext k
  rw [involution_coeff, coeff_single, coeff_single, Finsupp.single_apply, Finsupp.single_apply]
  have he : g = k⁻¹ ↔ g⁻¹ = k := by
    rw [← inv_eq_iff_eq_inv]
  by_cases hk : g = k⁻¹
  · rw [ite_eq_left hk, ite_eq_left (he.1 hk)]
  · rw [ite_eq_right hk, ite_eq_right (fun hh => hk (he.2 hh)), star_zero ℂ]

noncomputable def ofGroup : G →* Alg G := MonoidAlgebra.of ℂ G

@[simp] theorem involution_ofGroup (g : G) : involution (ofGroup g) = ofGroup g⁻¹ := by
  change involution (single g 1) = single g⁻¹ 1
  rw [involution_single, star_one]

theorem involution_mul (x y : Alg G) : involution (x * y) = involution y * involution x := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    induction y using MonoidAlgebra.induction_on with
    | of h =>
      change involution (ofGroup g * ofGroup h) = involution (ofGroup h) * involution (ofGroup g)
      simp only [← map_mul, involution_ofGroup, mul_inv_rev]
    | add y z hy hz => simp only [mul_add, involution_add, hy, hz, add_mul]
    | smul c y hy => simp only [mul_smul_comm, involution_smul, hy, smul_mul_assoc]
  | add x z hx hz => simp only [add_mul, involution_add, hx, hz, mul_add]
  | smul c x hx => simp only [smul_mul_assoc, involution_smul, hx, mul_smul_comm]

noncomputable scoped instance instStarGroupAlgebra : StarRing (Alg G) where
  star := involution
  star_involutive := involution_involution
  star_mul := involution_mul
  star_add := involution_add

scoped instance instStarGroupAlgebraComplex : StarModule ℂ (Alg G) where
  star_smul := involution_smul

scoped instance instStarGroupAlgebraReal : StarModule ℝ (Alg G) where
  star_smul := involution_smul_real

@[simp] theorem star_ofGroup (g : G) : star (ofGroup g) = ofGroup g⁻¹ :=
  involution_ofGroup g

theorem star_ofGroup_mul (g : G) : star (ofGroup g) * ofGroup g = 1 := by
  rw [star_ofGroup, ← map_mul, inv_mul_cancel, map_one]

@[simp] theorem star_coeff (x : Alg G) (g : G) : (star x).coeff g = star (x.coeff g⁻¹) :=
  involution_coeff x g

end Papers.LowTotalDegree.BCSHalting.ComplexGroupAlgebraStar
