module
public import Papers.LowTotalDegree.BCSHalting.CenterMarkovNormalized
public import Papers.LowTotalDegree.BCSHalting.CenterSpectralContraction
public import Papers.LowTotalDegree.BCSHalting.HeldRestrictedKernel
import Mathlib.Tactic

/-! Energy of the actual lazy center walk on arbitrary real coefficient
vectors. Restricting to a held block can only discard Dirichlet energy. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterWalkEnergy
open Matrix Finset CenterSignRounding CenterMarkovWalk CenterMarkovNormalized
open CenterSpectralContraction SlofstraSixRows WeightedCoareaEnergy
open HeldRestrictedKernel WeightedRestrictedBoundary WeightedAlmostErgodic
open scoped BigOperators Matrix.Norms.Frobenius
variable {J n S : Type} [Fintype J] [DecidableEq J] [Fintype n] [DecidableEq n]
  [Fintype S]
variable (A : Atoms J n) (U : S → unitary (Matrix n n ℂ))

theorem commutator_conjugate_norm (T : unitary (Matrix n n ℂ)) (X : Matrix n n ℂ) :
    ‖(T : Matrix n n ℂ) * X - X * (T : Matrix n n ℂ)‖ = ‖conjugate T X - X‖ := by
  have he : ((T : Matrix n n ℂ) * X - X * (T : Matrix n n ℂ)) * star (T : Matrix n n ℂ)
      = conjugate T X - X := by
    rw [Matrix.sub_mul, Matrix.mul_assoc X,
      show (T : Matrix n n ℂ) * star (T : Matrix n n ℂ) = 1 from Unitary.coe_mul_star_self T,
      Matrix.mul_one]
    rfl
  rw [← he]
  exact (frobenius_mul_unitary (star T) _).symm

theorem sym_overlap_energy_sum (T : unitary (Matrix n n ℂ)) (f : J → ℝ) :
    (∑ i, ∑ j, overlap A (star T) i j * (f i - f j) ^ 2) =
      ∑ i, ∑ j, overlap A T i j * (f i - f j) ^ 2 := by
  simp_rw [overlap_star]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← neg_sub (f i) (f j), neg_sq]

theorem energy_lazy (f : J → ℝ) :
    energy (w A U) f =
      (𝔼 s, ‖(U s : Matrix n n ℂ) * form A f - form A f * (U s : Matrix n n ℂ)‖ ^ 2) /
        (4 * Fintype.card n : ℝ) := by
  have hpoint (i j : J) :
      w A U i j * (f i - f j) ^ 2 =
        ((𝔼 s, (overlap A (U s) i j + overlap A (star (U s)) i j) *
          (f i - f j) ^ 2) / 4) / (Fintype.card n : ℝ) := by
    simp only [w, WeightedMarkovLazy.lazyWeight, reversibleWeight, ← Finset.expect_div,
      ← Finset.expect_mul]
    by_cases hij : i = j
    · subst j
      simp
    · simp only [hij, ite_false, add_zero]
      ring
  unfold energy
  simp_rw [hpoint, ← Finset.sum_div, ← Finset.expect_sum_comm]
  have he (s : S) :
      (∑ i, ∑ j, (overlap A (U s) i j + overlap A (star (U s)) i j) * (f i - f j) ^ 2) =
        2 * ‖(U s : Matrix n n ℂ) * form A f - form A f * (U s : Matrix n n ℂ)‖ ^ 2 := by
    simp_rw [add_mul, Finset.sum_add_distrib, sym_overlap_energy_sum A]
    rw [commutator_conjugate_norm, overlap_difference_sq A, two_mul]
  simp_rw [he, ← Finset.mul_expect]
  ring

variable {X : Type} [Fintype X] [DecidableEq X]

theorem held_energy_le (μ : X → ℝ) (p : X → X → ℝ) (B : X → Bool) (f : X → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (hb : 0 < cutMass μ B) :
    energy (heldWeight μ p B) f ≤ energy p f / cutMass μ B := by
  unfold energy
  rw [div_right_comm]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro j _
  unfold heldWeight
  by_cases hij : i = j
  · subst j
    simp
  · simp only [hij, and_false, ite_false, add_zero, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hb.le
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    unfold restricted
    split
    · rfl
    · exact hp i j

end Papers.LowTotalDegree.BCSHalting.CenterWalkEnergy
