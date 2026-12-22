module

public import Papers.LowTotalDegree.BCSHalting.ComparisonOperatorCauchy
public import Papers.LowTotalDegree.BCSHalting.ExtendedAffineGame
import Mathlib.Tactic

/-! Transport of the ordered mask products into the density pairing. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.ComparisonOperatorCauchy

open Matrix Finset TraceCharacter QuantumParallelRepetition
open scoped Kronecker ComplexOrder MatrixOrder

variable {F I J n m : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
  [Fintype I] [Fintype J] [Fintype n] [Fintype m]

open Classical in
theorem coeff_map_linear {K V W : Type} [Fintype K]
    [AddCommGroup V] [AddCommGroup W] [Module ℝ V] [Module ℝ W]
    (C : V →ₗ[ℝ] W) (f : (K → F) → V) (a : K → F) :
    coeff (fun x => C (f x)) a = C (coeff f a) := by
  simp only [coeff, LinearMap.map_smul, map_sum]

open Classical in
omit [Fintype n] [Fintype m] in
theorem coeff_kronecker_left {K : Type} [Fintype K]
    (f : (K → F) → Matrix n n ℂ) (B : Matrix m m ℂ) (a : K → F) :
    coeff (fun x => f x ⊗ₖ B) a = coeff f a ⊗ₖ B :=
  coeff_map_linear ((Matrix.kroneckerBilinear (R := ℝ)).flip B) f a

open Classical in
omit [Fintype n] [Fintype m] in
theorem coeff_kronecker_right {K : Type} [Fintype K]
    (A : Matrix n n ℂ) (f : (K → F) → Matrix m m ℂ) (a : K → F) :
    coeff (fun x => A ⊗ₖ f x) a = A ⊗ₖ coeff f a :=
  coeff_map_linear (Matrix.kroneckerBilinear (R := ℝ) A) f a

open Classical in
/-- The same mask average as in the row experiment, prior to taking the trace
against the state. The order is: unshifted x, shifted x, then y. -/
noncomputable def rowAverage
    (L : Matrix J I F) (c : J → F)
    (P : (I → F) → (I → F) → (J → F) → Matrix (n × m) (n × m) ℂ) :
    Matrix (n × m) (n × m) ℂ :=
  ((Fintype.card (J → F) : ℝ)⁻¹) • ∑ s, vectorSign c s •
    ((Fintype.card (I → F) : ℝ)⁻¹) • ∑ h, P h (h + L.transpose.mulVec s) s

open Classical in
theorem rowAverage_as_product (L : Matrix J I F) (c : J → F)
    (U V : (I → F) → Matrix (n × m) (n × m) ℂ)
    (W : (J → F) → Matrix (n × m) (n × m) ℂ) :
    rowAverage L c (fun h k s => U h * V k * W s) =
      ∑ a, coeff U a * coeff V a * coeff W (L.mulVec a + c) := by
  simpa only [rowAverage, one_smul, Matrix.sum_mul, smul_mul_assoc] using
    (comparison_mask_identity U V W L c (1 : F))

set_option linter.unusedFintypeInType false in
open Classical in
theorem first_mask_operator (L : Matrix J I F) (c : J → F)
    (U : (I → F) → Matrix n n ℂ)
    (V : (I → F) → Matrix m m ℂ) (W : (J → F) → Matrix m m ℂ) :
    rowAverage L c (fun h k s => U h ⊗ₖ (V k * W s)) =
      ∑ a, coeff U a ⊗ₖ (coeff V a * coeff W (L.mulVec a + c)) := by
  have h := rowAverage_as_product L c (fun h => U h ⊗ₖ (1 : Matrix m m ℂ))
    (fun k => (1 : Matrix n n ℂ) ⊗ₖ V k)
    (fun s => (1 : Matrix n n ℂ) ⊗ₖ W s)
  simpa only [coeff_kronecker_left, coeff_kronecker_right,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul] using h

set_option linter.unusedFintypeInType false in
open Classical in
theorem second_mask_operator (L : Matrix J I F) (c : J → F)
    (U : (I → F) → Matrix n n ℂ)
    (V : (I → F) → Matrix m m ℂ) (W : (J → F) → Matrix m m ℂ) :
    rowAverage L c (fun h k s => U k ⊗ₖ (V h * W s)) =
      ∑ a, coeff U a ⊗ₖ (coeff V a * coeff W (L.mulVec a + c)) := by
  have h := rowAverage_as_product L c (fun h => (1 : Matrix n n ℂ) ⊗ₖ V h)
    (fun k => U k ⊗ₖ (1 : Matrix m m ℂ))
    (fun s => (1 : Matrix n n ℂ) ⊗ₖ W s)
  simpa only [coeff_kronecker_left, coeff_kronecker_right,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul] using h

set_option linter.unusedFintypeInType false in
open Classical in
theorem third_mask_operator (L : Matrix J I F) (c : J → F)
    (U : (J → F) → Matrix n n ℂ)
    (V W : (I → F) → Matrix m m ℂ) :
    rowAverage L c (fun h k s => U s ⊗ₖ (V h * W k)) =
      ∑ a, coeff U (L.mulVec a + c) ⊗ₖ (coeff V a * coeff W a) := by
  have h := rowAverage_as_product L c (fun h => (1 : Matrix n n ℂ) ⊗ₖ V h)
    (fun k => (1 : Matrix n n ℂ) ⊗ₖ W k)
    (fun s => U s ⊗ₖ (1 : Matrix m m ℂ))
  simpa only [coeff_kronecker_left, coeff_kronecker_right,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul] using h

open Classical in
/-- All three forward-ordered real comparison estimates, with exactly the
same question law as the decoded game. The hypotheses on the observable
families are pointwise; the two x families on Bob need not commute. -/
theorem three_real_row_bounds {X Y : Type} [Fintype X] [Fintype Y]
    (G : Game X Y (I → F) (J → F)) (ρ : DensityMatrix (n × m))
    (L : X → Y → Matrix J I F) (c : X → Y → (J → F))
    (hG : ∀ x y a b, G.predicate x y a b = true ↔ b = (L x y).mulVec a + c x y)
    (A₀ A₁ : X → (I → F) → Matrix n n ℂ) (A₂ : Y → (J → F) → Matrix n n ℂ)
    (X₀ X₁ : X → (I → F) → Matrix m m ℂ) (X₂ : Y → (J → F) → Matrix m m ℂ)
    (hA₀ : ∀ x i, star (A₀ x i) * A₀ x i ≤ 1)
    (hA₁ : ∀ x i, star (A₁ x i) * A₁ x i ≤ 1)
    (hA₂ : ∀ y i, star (A₂ y i) * A₂ y i ≤ 1)
    (hX₀ : ∀ x i, star (X₀ x i) * X₀ x i ≤ 1)
    (hX₁ : ∀ x i, star (X₁ x i) * X₁ x i ≤ 1)
    (hX₂ : ∀ y i, star (X₂ y i) * X₂ y i ≤ 1)
    (hh₀ : ∀ x i, (X₀ x i).IsHermitian) (hh₁ : ∀ x i, (X₁ x i).IsHermitian) :
    (|∑ x, ∑ y, G.questionWeight x y * expect ρ
      (rowAverage (L x y) (c x y) fun h k s => A₀ x h ⊗ₖ (X₁ x k * X₂ y s))| ≤
      √(entangledValue G)) ∧
    (|∑ x, ∑ y, G.questionWeight x y * expect ρ
      (rowAverage (L x y) (c x y) fun h k s => A₁ x k ⊗ₖ (X₀ x h * X₂ y s))| ≤
      √(entangledValue G)) ∧
    (|∑ x, ∑ y, G.questionWeight x y * expect ρ
      (rowAverage (L x y) (c x y) fun h k s => A₂ y s ⊗ₖ (X₀ x h * X₁ x k))| ≤
      √(entangledValue G)) := by
  let g (x : X) (y : Y) (a : I → F) := (L x y).mulVec a + c x y
  constructor
  · simpa only [first_mask_operator, expect, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, g]
      using abs_graph_fourier_ordered_le G ρ g hG A₀ X₁ X₂ hA₀ hX₁ hh₁ hX₂
  constructor
  · simpa only [second_mask_operator, expect, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, g]
      using abs_graph_fourier_ordered_le G ρ g hG A₁ X₀ X₂ hA₁ hX₀ hh₀ hX₂
  · simpa only [third_mask_operator, expect, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, g]
      using abs_graph_fourier_swapped_le G ρ g hG A₂ X₀ X₁ hA₂ hX₀ hh₀ hX₁

end Papers.LowTotalDegree.BCSHalting.ComparisonOperatorCauchy
