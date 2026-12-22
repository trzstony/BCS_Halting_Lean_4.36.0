module
public import Papers.LowTotalDegree.BCSHalting.CenterWalkEnergy
public import Papers.LowTotalDegree.BCSHalting.WeightedApproxFixed
public import Papers.LowTotalDegree.BCSHalting.ALTMatrixSmoothing
import Mathlib.Tactic

/-! The genuine lazy weighted walk is the finite conditional-mean compression
of the matrix transition. We record its exact weighted-norm geometry,
including zero-trace atoms, to pass fixed powers to the tracial quotient. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterWalkSmoothing
open Matrix Finset CenterSignRounding CenterMarkovWalk CenterMarkovNormalized
open WeightedApproxFixed WeightedCoareaEnergy PolarCornerError
open scoped BigOperators Matrix.Norms.Frobenius



variable {J n S : Type} [Fintype J] [DecidableEq J] [Fintype n] [DecidableEq n]
  [Fintype S]
local notation "M" => Matrix n n ℂ
variable (A : Atoms J n) (U : S → unitary M)

def walk (A : Atoms J n) (U₀ : S → unitary M) : (J → ℝ) →ₗ[ℝ] (J → ℝ) := by
  let E : J → J → ℝ := w A U₀
  refine
    { toFun := applyWalk (μ A) E
      map_add' := ?_
      map_smul' := ?_ }
  · intro f g
    funext j
    simp only [applyWalk, Pi.add_apply, mul_add, sum_add_distrib, add_div]
  · intro a f
    funext j
    change (∑ x, E j x * (a * f x)) / μ A j = a * ((∑ x, E j x * f x) / μ A j)
    rw [← mul_div_assoc, mul_sum]
    congr 1
    exact sum_congr rfl fun x _ => by ring

theorem walk_pos (A : Atoms J n) (U₀ : S → unitary M)
    (f : J → ℝ) (hf : ∀ i, 0 ≤ f i) (i : J) : 0 ≤ walk A U₀ f i := by
  change 0 ≤ (∑ j, w A U₀ i j * f j) / (weight A i / Fintype.card n)
  exact div_nonneg (sum_nonneg fun j _ => mul_nonneg (w_nonneg A U₀ i j) (hf j))
    (div_nonneg (weight_nonneg A i) (by positivity))

theorem walk_mean [Nonempty S] [Nonempty n] (A : Atoms J n) (U : S → unitary M) (f : J → ℝ) :
    ∑ i, μ A i * walk A U f i = ∑ i, μ A i * f i := by
  change (∑ i, μ A i * applyWalk (μ A) (w A U) f i) = _
  simp_rw [weight_mul_apply (μ A) (w A U) f (w_nonneg A U) (w_rows A U)]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  have hsym : ∑ i, w A U i j * f j = ∑ i, w A U j i * f j :=
    sum_congr rfl fun i _ => by rw [w_symm A U i j]
  rw [hsym, ← sum_mul, w_rows]

theorem walk_preserves_bound [Nonempty S] [Nonempty n] (A : Atoms J n) (U : S → unitary M)
    (f : J → ℝ) (hf : ∀ i, |f i| ≤ 1) (i : J) :
    |walk A U f i| ≤ 1 := by
  change |(∑ j, w A U i j * f j) / μ A i| ≤ 1
  have hμ : 0 ≤ μ A i := div_nonneg (weight_nonneg A i) (by positivity)
  rw [abs_div, abs_of_nonneg hμ]
  by_cases hz : μ A i = 0
  · simp [hz]
  apply (div_le_iff₀ (lt_of_le_of_ne hμ (Ne.symm hz))).mpr
  rw [one_mul, ← w_rows A U i]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_of_nonneg (w_nonneg A U i j)]
  exact mul_le_of_le_one_right (w_nonneg A U i j) (hf j)

theorem walk_pow_pos (A : Atoms J n) (U : S → unitary M) (k : ℕ) (f : J → ℝ)
    (hf : ∀ i, 0 ≤ f i) : ∀ i, 0 ≤ (walk A U ^ k) f i := by
  induction k with
  | zero => exact hf
  | succ k ih =>
      rw [pow_succ']
      exact walk_pos A U _ ih

theorem walk_pow_mean [Nonempty S] [Nonempty n] (A : Atoms J n) (U : S → unitary M)
    (k : ℕ) (f : J → ℝ) :
    ∑ i, μ A i * (walk A U ^ k) f i = ∑ i, μ A i * f i := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [pow_succ']
      exact (walk_mean A U ((walk A U ^ k) f)).trans ih

theorem walk_pow_preserves_bound [Nonempty S] [Nonempty n]
    (A : Atoms J n) (U : S → unitary M) (k : ℕ) (f : J → ℝ) (hf : ∀ i, |f i| ≤ 1) :
    ∀ i, |(walk A U ^ k) f i| ≤ 1 := by
  induction k with
  | zero => exact hf
  | succ k ih =>
      rw [pow_succ']
      exact walk_preserves_bound A U _ ih

theorem center_trace_norm_le (X : M) : ‖center A X‖ ≤ ‖X‖ := by
  have h := sq_nonneg ‖X - center A X‖
  rw [square_difference, show center A X = form A (coeff A X) from rfl,
    (form_hermitian A _).eq, trace_form_mul, norm_sq_form] at h
  have hsum : (∑ j, coeff A X j * (Matrix.trace (A.p j * X)).re) =
      ∑ j, weight A j * coeff A X j ^ 2 := by
    apply sum_congr rfl
    intro j _
    rw [← weighted_coeff A X]
    ring
  rw [hsum] at h
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [show center A X = form A (coeff A X) from rfl, norm_sq_form]
  linarith only [h]

theorem center_sub (X Y : M) : center A X - center A Y = center A (X - Y) := by
  unfold center
  rw [form_sub]
  congr 1
  funext j
  simp only [coeff, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, sub_div]

theorem center_apply_form (f : J → ℝ) : center A (form A f) = form A f := by
  unfold center form
  apply sum_congr rfl
  intro j _
  by_cases hj : weight A j = 0
  · rw [weight_zero_p A j hj, smul_zero, smul_zero]
  · congr 1
    change ((coeff A (form A f) j : ℝ) : ℂ) = _
    congr 1
    apply (div_eq_iff hj).2
    rw [mul_comm (f j), ← weighted_coeff A (form A f) j]
    rw [weighted_coeff A (form A f) j]
    have he : A.p j * form A f = (f j : ℂ) • A.p j := by
      unfold form
      simp [Matrix.mul_sum, A.mul]
    rw [he, Matrix.trace_smul]
    simp [weight, mul_comm]

end Papers.LowTotalDegree.BCSHalting.CenterWalkSmoothing
