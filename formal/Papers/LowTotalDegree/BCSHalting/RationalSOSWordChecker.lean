module

public import Papers.LowTotalDegree.BCSHalting.PrimitiveGaussianCodes
public import Papers.LowTotalDegree.BCSHalting.GaussianRationalSOSResidual
public import Mathlib.Data.Nat.Find
import Mathlib.Tactic

/-! An exact rational matrix-group certificate checker on words and
natural-number coefficient codes. The only group operation used in
checking a collected coefficient is a Boolean word equality. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.RationalSOSWordChecker

open ComplexGroupAlgebraStar GroupAlgebraSOSOrderUnit GaussianRationalGroupAlgebra
open GaussianRationalSOSResidual MonoidAlgebra
open scoped ComplexGroupAlgebraStar

abbrev Poly (W : Type) := List (W × PrimitiveGaussianCodes.Code)
abbrev Certificate (W : Type) := List (PrimitiveGaussianCodes.RatCode × Poly W)

variable {W G : Type} [Group G]

def polynomialNeg (p : Poly W) : Poly W :=
  p.map fun (w, c) => (w, PrimitiveGaussianCodes.neg c)

def polynomialStar (inv : W → W) (p : Poly W) : Poly W :=
  p.map fun (w, c) => (inv w, PrimitiveGaussianCodes.conj c)

def polynomialMul (mul : W → W → W) (p q : Poly W) : Poly W :=
  p.flatMap fun (x, a) => q.map fun (y, b) => (mul x y, PrimitiveGaussianCodes.mul a b)

def polynomialScale (r : PrimitiveGaussianCodes.RatCode) (p : Poly W) : Poly W :=
  p.map fun (w, c) => (w, PrimitiveGaussianCodes.scale r c)

def expand (mul : W → W → W) (inv : W → W) (c : Certificate W) : Poly W :=
  c.flatMap fun (r, p) => polynomialScale r (polynomialMul mul (polynomialStar inv p) p)

def coeffAt (eqWord : W → W → Bool) (w : W) : Poly W → PrimitiveGaussianCodes.Code
  | [] => PrimitiveGaussianCodes.zeroG
  | (g, c) :: p =>
    if eqWord g w then PrimitiveGaussianCodes.add c (coeffAt eqWord w p)
    else coeffAt eqWord w p

def polynomialZero (eqWord : W → W → Bool) (p : Poly W) : Bool :=
  p.all fun (w, _) => PrimitiveGaussianCodes.isZero (coeffAt eqWord w p)

def accepts (eqWord : W → W → Bool) (mul : W → W → W) (inv : W → W)
    (target : Poly W) (c : Certificate W) : Bool :=
  (c.all fun p => PrimitiveGaussianCodes.ratNonneg p.1) &&
    polynomialZero eqWord (expand mul inv c ++ polynomialNeg target)

noncomputable def interpret (denote : W → G) (p : Poly W) : Alg G :=
  (p.map fun (w, c) => MonoidAlgebra.single (denote w) (embed (PrimitiveGaussianCodes.value c))).sum

@[simp] theorem interpret_nil (d : W → G) : interpret d [] = 0 := rfl

@[simp] theorem interpret_cons (d : W → G) (w : W) (c : PrimitiveGaussianCodes.Code) (p : Poly W) :
    interpret d ((w, c) :: p) =
      MonoidAlgebra.single (d w) (embed (PrimitiveGaussianCodes.value c)) + interpret d p := rfl

@[simp] theorem interpret_append (d : W → G) (p q : Poly W) :
    interpret d (p ++ q) = interpret d p + interpret d q := by simp [interpret]

theorem interpret_neg (d : W → G) (p : Poly W) :
    interpret d (polynomialNeg p) = -interpret d p := by
  induction p with
  | nil => simp [polynomialNeg]
  | cons a p ih =>
    obtain ⟨w, c⟩ := a
    simp only [polynomialNeg, List.map_cons, interpret_cons, PrimitiveGaussianCodes.value_neg,
      map_neg, MonoidAlgebra.single_neg, neg_add_rev]
    rw [← ih]
    abel

theorem interpret_star (d : W → G) (inv : W → W) (h : ∀ w, d (inv w) = (d w)⁻¹) (p : Poly W) :
    interpret d (polynomialStar inv p) = star (interpret d p) := by
  induction p with
  | nil => simp [polynomialStar]
  | cons a p ih =>
    obtain ⟨w, c⟩ := a
    simp only [polynomialStar, List.map_cons, interpret_cons, PrimitiveGaussianCodes.value_conj,
      embed_star, h, star_add]
    rw [← ih]
    rw [show star (single (d w) (embed (PrimitiveGaussianCodes.value c))) =
      single (d w)⁻¹ (star (embed (PrimitiveGaussianCodes.value c))) from involution_single _ _]
    rfl

private theorem interpret_monomial_mul (d : W → G) (mul : W → W → W)
    (h : ∀ x y, d (mul x y) = d x * d y) (x : W) (a : PrimitiveGaussianCodes.Code) (p : Poly W) :
    interpret d (p.map (fun (y, b) => (mul x y, PrimitiveGaussianCodes.mul a b))) =
      single (d x) (embed (PrimitiveGaussianCodes.value a)) * interpret d p := by
  induction p with
  | nil => simp
  | cons s p ih =>
    obtain ⟨y, b⟩ := s
    simp only [List.map_cons, interpret_cons, PrimitiveGaussianCodes.value_mul, map_mul, ih, h,
      mul_add, MonoidAlgebra.single_mul_single]

theorem interpret_mul (d : W → G) (mul : W → W → W)
    (h : ∀ x y, d (mul x y) = d x * d y) (p q : Poly W) :
    interpret d (polynomialMul mul p q) = interpret d p * interpret d q := by
  induction p with
  | nil => simp [polynomialMul]
  | cons a p ih =>
    obtain ⟨x, c⟩ := a
    unfold polynomialMul
    rw [List.flatMap_cons, interpret_append, interpret_monomial_mul d mul h]
    change _ * interpret d q + interpret d (polynomialMul mul p q) = _
    rw [ih, interpret_cons, add_mul]

theorem interpret_scale (d : W → G) (r : PrimitiveGaussianCodes.RatCode) (p : Poly W) :
    interpret d (polynomialScale r p) =
      (PrimitiveGaussianCodes.ratValue r : ℝ) • interpret d p := by
  induction p with
  | nil => simp [polynomialScale]
  | cons a p ih =>
    obtain ⟨w, c⟩ := a
    simp only [polynomialScale, List.map_cons, interpret_cons, PrimitiveGaussianCodes.value_scale,
      map_smul, smul_add]
    change single (d w) (PrimitiveGaussianCodes.ratValue r •
      embed (PrimitiveGaussianCodes.value c))
      + interpret d (polynomialScale r p) = _
    rw [ih, ← MonoidAlgebra.smul_single]
    rw [← algebraMap_smul ℝ (PrimitiveGaussianCodes.ratValue r)
      (single (d w) (embed (PrimitiveGaussianCodes.value c)))]
    rfl

noncomputable def interpretCert (d : W → G) (c : Certificate W) : List (ℚ × Alg G) :=
  c.map fun (r, p) => (PrimitiveGaussianCodes.ratValue r, interpret d p)

theorem interpret_expand (d : W → G) (mul : W → W → W) (inv : W → W)
    (hm : ∀ x y, d (mul x y) = d x * d y) (hi : ∀ w, d (inv w) = (d w)⁻¹)
    (c : Certificate W) :
    interpret d (expand mul inv c) = ((interpretCert d c).map term).sum := by
  induction c with
  | nil => rfl
  | cons a c ih =>
    obtain ⟨r, p⟩ := a
    unfold expand
    rw [List.flatMap_cons, interpret_append, interpret_scale, interpret_mul d mul hm,
      interpret_star d inv hi]
    change _ + interpret d (expand mul inv c) = _
    rw [ih]
    rfl

theorem coeffAt_spec (d : W → G) (eqWord : W → W → Bool)
    (he : ∀ x y, eqWord x y = true ↔ d x = d y) (w : W) (p : Poly W) :
    embed (PrimitiveGaussianCodes.value (coeffAt eqWord w p)) = (interpret d p).coeff (d w) := by
  classical
  induction p with
  | nil => simp [coeffAt]
  | cons q p ih =>
    obtain ⟨g,c⟩ := q
    by_cases hg : d g = d w
    · have hb := (he g w).mpr hg
      simp [coeffAt, hb, ih, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single, hg]
    · have hb : eqWord g w = false := Bool.eq_false_iff.mpr (fun h => hg ((he g w).mp h))
      simp [coeffAt, hb, ih, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single, hg]

private theorem coeff_zero_of_not_named (d : W → G) (g : G) (p : Poly W)
    (h : ∀ w ∈ p, d w.1 ≠ g) : (interpret d p).coeff g = 0 := by
  classical
  induction p with
  | nil => simp
  | cons q p ih =>
    obtain ⟨w, c⟩ := q
    have hw := h (w, c) List.mem_cons_self
    have hp := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single, hw, hp]

theorem polynomialZero_spec (d : W → G) (eqWord : W → W → Bool)
    (he : ∀ x y, eqWord x y = true ↔ d x = d y) (p : Poly W) :
    polynomialZero eqWord p = true ↔ interpret d p = 0 := by
  classical
  rw [polynomialZero, List.all_eq_true]
  constructor
  · intro h
    apply MonoidAlgebra.ext
    apply Finsupp.ext
    intro g
    by_cases hg : ∃ q ∈ p, d q.1 = g
    · obtain ⟨⟨w, c⟩, hw, rfl⟩ := hg
      have hz := (PrimitiveGaussianCodes.isZero_spec _).mp (h (w, c) hw)
      rw [← coeffAt_spec d eqWord he, hz]
      simp
    · exact coeff_zero_of_not_named d g p (fun w hw heq => hg ⟨w, hw, heq⟩)
  · intro hp q hq
    apply (PrimitiveGaussianCodes.isZero_spec _).2
    apply embed_injective
    rw [coeffAt_spec d eqWord he, hp, map_zero]
    rfl

theorem accepts_spec (d : W → G) (eqWord : W → W → Bool) (mul : W → W → W) (inv : W → W)
    (he : ∀ x y, eqWord x y = true ↔ d x = d y)
    (hm : ∀ x y, d (mul x y) = d x * d y) (hi : ∀ w, d (inv w) = (d w)⁻¹)
    (target : Poly W) (c : Certificate W) :
    accepts eqWord mul inv target c = true ↔
      (∀ q ∈ c, 0 ≤ PrimitiveGaussianCodes.ratValue q.1) ∧
        ((interpretCert d c).map term).sum = interpret d target := by
  unfold accepts
  rw [Bool.and_eq_true, List.all_eq_true, polynomialZero_spec d eqWord he, interpret_append,
    interpret_expand d mul inv hm hi, interpret_neg, ← sub_eq_add_neg, sub_eq_zero]
  simp only [PrimitiveGaussianCodes.ratNonneg_spec]

end Papers.LowTotalDegree.BCSHalting.RationalSOSWordChecker
