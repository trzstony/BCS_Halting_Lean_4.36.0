module
public import Papers.LowTotalDegree.BCSHalting.CenterWalkSmoothing
import Mathlib.Tactic

/-! The exact compression of the ambient lazy conjugation average under
the finite trace-orthogonal center projection. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterWalkCompression
open Matrix Finset CenterSignRounding CenterMarkovWalk CenterMarkovNormalized
open CenterWalkSmoothing WeightedApproxFixed ALTMatrixSmoothing
open scoped BigOperators Matrix.Norms.Frobenius

variable {J n S : Type} [Fintype J] [DecidableEq J] [Fintype n] [DecidableEq n]
  [Fintype S] [Nonempty S] [Nonempty n]
local notation "M" => Matrix n n ℂ
variable (A : Atoms J n) (U : S → unitary M)

def coeffMap (j : J) : M →ₗ[ℝ] ℝ where
  toFun X := coeff A X j
  map_add' X Y := by
    simp only [coeff, Matrix.mul_add, Matrix.trace_add, Complex.add_re, add_div]
  map_smul' a X := by
    change (A.p j * (a • X)).trace.re / weight A j = a * ((A.p j * X).trace.re / weight A j)
    rw [mul_smul_comm, Matrix.trace_smul, Complex.smul_re, smul_eq_mul, mul_div_assoc]

omit [Nonempty n] in
theorem weighted_coeff_form (f : J → ℝ) (j : J) :
    weight A j * coeff A (form A f) j = weight A j * f j := by
  rw [weighted_coeff]
  have he : A.p j * form A f = (f j : ℂ) • A.p j := by
    unfold form
    simp [Matrix.mul_sum, A.mul]
  rw [he, Matrix.trace_smul]
  simp [weight, mul_comm]

theorem walk_compression (A : Atoms J n) (U : S → unitary M) (f : J → ℝ) :
    form A (walk A U f) = center A (transition U (form A f)) := by
  let X := form A f
  have hcard : (Fintype.card n : ℝ) ≠ 0 := by positivity
  have hnormalize (j : J) : weight A j * walk A U f j =
      ∑ i, WeightedMarkovLazy.lazyWeight (reversibleWeight A U) (weight A) j i * f i := by
    have h := weight_mul_apply (μ A) (w A U) f (w_nonneg A U) (w_rows A U) j
    simp only [μ, w, div_mul_eq_mul_div, ← sum_div] at h
    exact (div_left_inj₀ hcard).mp h
  unfold center form
  apply sum_congr rfl
  intro j _
  by_cases hz : weight A j = 0
  · simp only [weight_zero_p A j hz, smul_zero]
  congr 1
  apply congrArg Complex.ofReal
  change (walk A U f j : ℝ) = coeff A (transition U X) j
  apply mul_left_cancel₀ hz
  rw [hnormalize, ← lazy_weight_operator A U f]
  have hc : (Fintype.card S : ℝ) ≠ 0 := by positivity
  have hcoeff : coeff A (transition U X) j =
      coeff A X j / 2 + (𝔼 g, (coeff A (conjMap (U g) X) j +
        coeff A (conjMap (star (U g)) X) j) / 4) := by
    change coeffMap A j (transition U X) = _
    rw [transition_apply, map_add, map_smul, map_smul, map_sum]
    simp only [map_add, coeffMap, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul,
      Fintype.expect_eq_sum_div_card, ← sum_div]
    field_simp [hc]
  rw [hcoeff]
  simp only [conjMap_apply, star_eq_conjTranspose, Unitary.coe_star]
  rw [mul_add, mul_add, ← mul_div_assoc, ← mul_div_assoc, weighted_coeff_form]

end Papers.LowTotalDegree.BCSHalting.CenterWalkCompression
