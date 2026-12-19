module

public import Papers.LowTotalDegree.BCSHalting.GaussianRationalSOSCandidate
public import Papers.LowTotalDegree.BCSHalting.RationalSOSWordChecker
public import Papers.LowTotalDegree.BCSHalting.EffectiveCommutatorSOS
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic

/-! Evaluate the Gram identity in any unitary representation. In use the
group is the free group, so no tested identity is required for positivity. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.GroupAlgebraOperatorForm

open ComplexGroupAlgebraStar GroupAlgebraSOSOrderUnit GroupAlgebraSOSSeparation
open GaussianRationalGroupAlgebra GaussianRationalSOSResidual RationalSOSWordChecker
open MonoidAlgebra
open scoped ComplexGroupAlgebraStar InnerProductSpace BigOperators

variable {G H W : Type} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def asEnd : (H ≃ₗᵢ[ℂ] H) →* Module.End ℂ H where
  toFun u := u.toLinearIsometry.toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl

def operator (π : G →* (H ≃ₗᵢ[ℂ] H)) : Alg G →ₐ[ℂ] Module.End ℂ H :=
  MonoidAlgebra.lift ℂ _ _ (asEnd.comp π)

@[simp] theorem operator_single (π : G →* (H ≃ₗᵢ[ℂ] H)) (g : G) (a : ℂ) (x : H) :
    operator π (single g a) x = a • π g x := by
  rw [operator, MonoidAlgebra.lift_single]
  rfl

@[simp] theorem operator_group (π : G →* (H ≃ₗᵢ[ℂ] H)) (g : G) (x : H) :
    operator π (ofGroup g) x = π g x := by
  change operator π (single g 1) x = π g x
  rw [operator_single, one_smul]

theorem operator_star_inner (π : G →* (H ≃ₗᵢ[ℂ] H)) (b : Alg G) (x y : H) :
    ⟪x, operator π (star b) y⟫_ℂ = ⟪operator π b x, y⟫_ℂ := by
  induction b using MonoidAlgebra.induction_on with
  | of g =>
    change ⟪x, operator π (star (ofGroup g)) y⟫_ℂ = ⟪operator π (ofGroup g) x, y⟫_ℂ
    rw [star_ofGroup, operator_group, operator_group, map_inv]
    exact ((π g).inner_map_eq_flip x y).symm
  | add u v hu hv =>
    simp only [star_add, map_add, LinearMap.add_apply, inner_add_right, inner_add_left, hu, hv]
  | smul c b hb =>
    simp only [star_smul, map_smul, LinearMap.smul_apply, inner_smul_left, inner_smul_right, hb]
    rfl

def expect (π : G →* (H ≃ₗᵢ[ℂ] H)) (x : H) : Alg G →ₗ[ℝ] ℝ :=
  Complex.reLm.comp (((innerSL ℂ x).toLinearMap.comp
    ((LinearMap.applyₗ (R := ℂ) x).comp (operator π).toLinearMap)).restrictScalars ℝ)

@[simp] theorem expect_apply (π : G →* (H ≃ₗᵢ[ℂ] H)) (x : H) (p : Alg G) :
    expect π x p = (⟪x, operator π p x⟫_ℂ).re := rfl

theorem expect_gram (π : G →* (H ≃ₗᵢ[ℂ] H)) (x : H) (b : Alg G) :
    expect π x (gram b) = ‖operator π b x‖ ^ 2 := by
  rw [expect_apply, gram, map_mul, mul_apply_eq_comp, operator_star_inner]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

theorem expect_term (π : G →* (H ≃ₗᵢ[ℂ] H)) (x : H) (q : ℚ × Alg G) :
    expect π x (term q) = (q.1 : ℝ) * ‖operator π q.2 x‖ ^ 2 := by
  rw [term, map_smul, expect_gram, smul_eq_mul]

theorem expect_defect (π : G →* (H ≃ₗᵢ[ℂ] H)) (x : H) (g : G) :
    expect π x (defect g).val = ‖π g x - x‖ ^ 2 := by
  change expect π x (gram (1 - ofGroup g)) = _
  rw [expect_gram, map_sub, map_one, LinearMap.sub_apply, operator_group]
  exact congrArg (fun r : ℝ => r ^ 2) (norm_sub_rev _ _)

theorem expect_candidate {J : Type} [Fintype J] (π : G →* (H ≃ₗᵢ[ℂ] H)) (x : H)
    (s : J → G) (g : G) (C β : ℝ) :
    expect π x (candidate s g C β).val =
      C * (∑ j, ‖π (s j) x - x‖ ^ 2) - ‖π g x - x‖ ^ 2 + β / 2 * ‖x‖ ^ 2 := by
  have h1 : expect π x (1 : Alg G) = ‖x‖ ^ 2 := by
    rw [expect_apply, map_one, one_apply_eq_self]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  simp only [candidate, Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul,
    Submodule.coe_sum, identity, map_add, map_sub, map_smul, map_sum,
    expect_defect, h1, smul_eq_mul]

/-- A coefficient-sum functional with arbitrary bounded or unbounded
values on the group. No multiplicativity is needed after collecting. -/
def weight (f : G → ℂ) : Alg G →ₗ[ℝ] ℝ :=
  Complex.reLm.comp (((Finsupp.linearCombination ℂ f).comp
    (MonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap).restrictScalars ℝ)

omit [Group G] in
@[simp] theorem weight_single (f : G → ℂ) (g : G) (c : ℂ) :
    weight f (single g c) = (c * f g).re := by
  simp [weight, Finsupp.linearCombination_single, smul_eq_mul, MonoidAlgebra.coeff_single]

private theorem sum_get {A R : Type} [AddCommMonoid R] (p : List A) (f : A → R) :
    (∑ j : Fin p.length, f (p.get j)) = (p.map f).sum := by
  rw [← List.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map p f)

theorem weight_interpret (d : W → G) (f : G → ℂ) (p : Poly W) :
    weight f (interpret d p) =
      ∑ j : Fin p.length,
        (embed (PrimitiveGaussianCodes.value (p.get j).2) * f (d (p.get j).1)).re := by
  rw [sum_get p (fun q => (embed (PrimitiveGaussianCodes.value q.2) * f (d q.1)).re)]
  induction p with
  | nil => simp
  | cons q p ih =>
    rcases q with ⟨w, c⟩
    simp only [interpret_cons, map_add, weight_single, List.map_cons, List.sum_cons, ih]

theorem expect_interpret (d : W → G) (π : G →* (H ≃ₗᵢ[ℂ] H)) (x : H) (p : Poly W) :
    expect π x (interpret d p) =
      EffectiveCommutatorSOS.form x (fun j : Fin p.length =>
        embed (PrimitiveGaussianCodes.value (p.get j).2)) (fun j => π (d (p.get j).1) x) := by
  unfold EffectiveCommutatorSOS.form
  rw [sum_get p (fun q => (embed (PrimitiveGaussianCodes.value q.2) * ⟪x, π (d q.1) x⟫_ℂ).re)]
  induction p with
  | nil => simp only [interpret_nil, map_zero, List.map_nil, List.sum_nil]
  | cons q p ih =>
    rcases q with ⟨w, c⟩
    rw [interpret_cons, map_add, ih, List.map_cons, List.sum_cons]
    congr 1
    rw [expect_apply, operator_single, inner_smul_right]

end Papers.LowTotalDegree.BCSHalting.GroupAlgebraOperatorForm
