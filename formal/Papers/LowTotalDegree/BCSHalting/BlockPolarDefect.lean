module
public import Papers.LowTotalDegree.BCSHalting.BlockDiagonalEnergy
public import Papers.LowTotalDegree.BCSHalting.PolarCornerBothSides
import Mathlib.Tactic

/-! Quantitative transfer from the original generators to their
block-diagonal polar unitaries on every test contraction. -/
@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.BlockPolarDefect
open Matrix Finset SlofstraSixRows UniformWordProjections UniformWordMatrix
open EffectiveMatrixSOS EffectiveConjugationError
open CornerWordTransport BlockDiagonalEnergy BlockDiagonalContractions PolarCornerBothSides
open scoped ComplexOrder Matrix.Norms.Frobenius
variable {n Y : Type} [Fintype n] [DecidableEq n] [Fintype Y]
local notation "M" => Matrix n n ℂ

theorem exists_polar_direct_sum (U : unitary M) {q : Y → M} (hq : Partition q) :
    ∃ (v : ∀ y, CornerUnitary (q y)) (V : unitary M),
      (V : M) = ∑ y, (v y).val ∧
      hsDistance U V ^ 2 ≤ ∑ y, ‖derivative (U : M) (q y)‖ ^ 2 := by
  classical
  have he (y : Y) := exists_both_errors U (q y) (hq.pos y).isHermitian (hq.idem y)
  choose v hv hu using he
  let V : unitary M := ⟨_, assembled_unitary hq v⟩
  refine ⟨v, V, rfl, ?_⟩
  rw [hsDistance, div_pow]
  change ‖(U : M) - ∑ y, (v y).val‖ ^ 2 / _ ≤ _
  rw [block_polar_error_sq U hq v]
  simp_rw [norm_derivative, div_pow, Finset.sum_div]
  exact sum_le_sum fun y _ => div_le_div_of_nonneg_right (hv y) (sq_nonneg _)

theorem normalized_conjugation_norm (U : unitary M) (X : M) :
    ‖normalizedVec (conjugate U X)‖ = ‖normalizedVec X‖ := by
  rw [norm_normalizedVec, norm_normalizedVec]
  unfold conjugate
  rw [show (U : M)ᴴ = (star U : unitary M).val from rfl,
    frobenius_mul_unitary, frobenius_unitary_mul]

theorem derivative_norm_le_two (U : unitary M) (X : M) (hX : (1 - Xᴴ * X).PosSemidef) :
    ‖derivative (U : M) X‖ ≤ 2 := by
  rw [norm_derivative_eq_conjugation U X, map_sub]
  have h := norm_sub_le (normalizedVec (conjugate U X)) (normalizedVec X)
  rw [normalized_conjugation_norm] at h
  linarith [normalizedVec_mem_unitBall X hX]

theorem commutator_squared_perturbation (U V : unitary M) (X : M)
    (hl : (1 - Xᴴ * X).PosSemidef) (hr : (1 - X * Xᴴ).PosSemidef) :
    |‖derivative (U : M) X‖ ^ 2 - ‖derivative (V : M) X‖ ^ 2| ≤
      8 * hsDistance U V := by
  let a := ‖derivative (U : M) X‖
  let b := ‖derivative (V : M) X‖
  have ha : a ≤ 2 := derivative_norm_le_two U X hl
  have hb : b ≤ 2 := derivative_norm_le_two V X hl
  have hs : |a - b| ≤ 2 * hsDistance U V := by
    unfold a b
    rw [norm_derivative_eq_conjugation U, norm_derivative_eq_conjugation V]
    apply (abs_norm_sub_norm_le _ _).trans
    rw [← map_sub, sub_sub_sub_cancel_right, norm_normalizedVec]
    exact conjugation_error X hl hr U V
  have hnon : 0 ≤ a + b := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hnUV : 0 ≤ 2 * hsDistance U V :=
    (abs_nonneg _).trans hs
  change |a ^ 2 - b ^ 2| ≤ _
  rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul, abs_of_nonneg hnon]
  nlinarith only [mul_le_mul hs (show a + b ≤ 4 by linarith) hnon hnUV]

end Papers.LowTotalDegree.BCSHalting.BlockPolarDefect
