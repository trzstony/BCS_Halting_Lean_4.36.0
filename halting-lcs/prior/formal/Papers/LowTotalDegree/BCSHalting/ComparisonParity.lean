module

public import Papers.LowTotalDegree.BCSHalting.ComparisonFourthMoment
import Mathlib.Tactic

/-! The algebraic part of Alice's parity argument. The three Bob reflections
need not commute. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.ComparisonOperatorCauchy

open Matrix QuantumParallelRepetition
open scoped ComplexOrder MatrixOrder Kronecker

variable {N : Type} [Fintype N] [DecidableEq N]

noncomputable def halfPair (V W : Matrix N N ℂ) : Matrix N N ℂ :=
  (1 / 2 : ℝ) • (V + W)

noncomputable def symProduct (V W : Matrix N N ℂ) : Matrix N N ℂ :=
  (1 / 2 : ℝ) • (V * W + W * V)

/-- The quadratic of the half-sum is the symmetric product, with no
commutation hypothesis on V and W. -/
theorem quadratic_halfPair (V W : Matrix N N ℂ)
    (hV : V * V = 1) (hW : W * W = 1) :
    quadratic (halfPair V W) = symProduct V W := by
  unfold quadratic halfPair symProduct
  rw [pow_two, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
  norm_num
  simp only [add_mul, mul_add, hV, hW]
  module

/-- Alice's row relation and pairwise commutation give an exact bound-free
identity for the two surviving Bob factors. -/
theorem row_parity_factor {n m : Type} [Fintype n] [DecidableEq n] [Fintype m]
    (Y₀ Y₁ Y₂ : Matrix n n ℂ) (Z₁ Z₂ : Matrix m m ℂ) (σ : ℝ)
    (h₀ : Y₀ * Y₀ = 1) (h₁ : Commute Y₁ Y₂) (hp : Y₀ * Y₁ * Y₂ = σ • 1) :
    symProduct (Y₁ ⊗ₖ Z₁) (Y₂ ⊗ₖ Z₂) = Y₀ ⊗ₖ (σ • symProduct Z₁ Z₂) := by
  have h : Y₁ * Y₂ = σ • Y₀ := by
    calc
      _ = Y₀ * (Y₀ * Y₁ * Y₂) := by simp only [← mul_assoc, h₀, one_mul]
      _ = _ := by simp only [hp, mul_smul_comm, mul_one]
  simp only [symProduct, ← Matrix.mul_kronecker_mul, ← h₁.eq, h,
    Matrix.smul_kronecker, Matrix.kronecker_add, Matrix.kronecker_smul,
    smul_add, smul_smul, mul_comm σ]

/-- The three-pair sum exactly captures the cross terms in the square of
the sum of three involutions. -/
theorem square_sum_three (V₀ V₁ V₂ : Matrix N N ℂ)
    (h₀ : V₀ * V₀ = 1) (h₁ : V₁ * V₁ = 1) (h₂ : V₂ * V₂ = 1) :
    (V₀ + V₁ + V₂)^2 = (3 : ℝ) • 1 +
      (2 : ℝ) • (symProduct V₀ V₁ + symProduct V₀ V₂ + symProduct V₁ V₂) := by
  simp only [pow_two, add_mul, mul_add, h₀, h₁, h₂, symProduct]
  module

/-- The Loewner interval of a Hermitian involution follows from the two
explicit squares. It does not require any norm or dimension assumption. -/
theorem reflection_bounds (V : Matrix N N ℂ) (hV : V.IsHermitian) (hV₂ : V * V = 1) :
    -1 ≤ V ∧ V ≤ 1 := by
  have hplus : (1 + V)ᴴ * (1 + V) = (2 : ℝ) • (1 + V) := by
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_one, hV.eq,
      Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hV₂]
    module
  have hminus : (1 - V)ᴴ * (1 - V) = (2 : ℝ) • (1 - V) := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hV.eq,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hV₂]
    module
  have hp := (Matrix.posSemidef_conjTranspose_mul_self (1 + V)).nonneg
  have hm := (Matrix.posSemidef_conjTranspose_mul_self (1 - V)).nonneg
  rw [hplus] at hp
  rw [hminus] at hm
  have hp' := smul_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) hp
  have hm' := smul_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) hm
  rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at hp' hm'
  exact ⟨sub_nonneg.mp (show 0 ≤ V - (-1) by
    simpa only [sub_neg_eq_add, add_comm V] using hp'),
    sub_nonneg.mp hm'⟩

/-- The reflection average used in the spectral quartic remains in the
Loewner interval, even for two noncommuting reflections. -/
theorem halfPair_bounds (V W : Matrix N N ℂ) (hV : V.IsHermitian) (hW : W.IsHermitian)
    (hV₂ : V * V = 1) (hW₂ : W * W = 1) :
    (halfPair V W).IsHermitian ∧ -1 ≤ halfPair V W ∧ halfPair V W ≤ 1 := by
  have h := reflection_bounds V hV hV₂
  have h' := reflection_bounds W hW hW₂
  refine ⟨?_, ?_, ?_⟩
  · exact IsSelfAdjoint.smul (IsSelfAdjoint.all (1 / 2 : ℝ))
      ((show IsSelfAdjoint V from hV).add (show IsSelfAdjoint W from hW))
  · have hl := smul_le_smul_of_nonneg_left (add_le_add h.1 h'.1)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    have he : (1 / 2 : ℝ) • (-(1 : Matrix N N ℂ) + -1) = -1 := by module
    exact he ▸ hl
  · have hr := smul_le_smul_of_nonneg_left (add_le_add h.2 h'.2)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    have he : (1 / 2 : ℝ) • ((1 : Matrix N N ℂ) + 1) = 1 := by module
    exact he ▸ hr

end Papers.LowTotalDegree.BCSHalting.ComparisonOperatorCauchy
