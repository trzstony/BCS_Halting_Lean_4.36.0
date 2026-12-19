module

public import Papers.LowTotalDegree.BCSHalting.ComparisonMeanPair

/-! Pointwise parity and state-vector energy identities for a comparison row. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.ComparisonOperatorCauchy

open Matrix QuantumParallelRepetition
open scoped Kronecker ComplexOrder MatrixOrder InnerProductSpace

variable {n m : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

theorem kronecker_reflection_square (A : Matrix n n ℂ) (B : Matrix m m ℂ)
    (hA : A * A = 1) (hB : B * B = 1) : (A ⊗ₖ B) * (A ⊗ₖ B) = 1 := by
  rw [← Matrix.mul_kronecker_mul, hA, hB, Matrix.one_kronecker_one]

omit [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] in
theorem kronecker_hermitian (A : Matrix n n ℂ) (B : Matrix m m ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (A ⊗ₖ B).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, hA.eq, hB.eq]

omit [Fintype m] [DecidableEq n] [DecidableEq m] in
theorem symProduct_hermitian {A B : Matrix n n ℂ}
    (ha : A.IsHermitian) (hb : B.IsHermitian) : (symProduct A B).IsHermitian := by
  unfold Matrix.IsHermitian symProduct
  rw [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_add,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, ha.eq, hb.eq, add_comm]

omit [DecidableEq m] in
/-- All three uses of Alice's parity, without commuting Bob's operators. -/
theorem three_parity_factors (Y₀ Y₁ Y₂ : Matrix n n ℂ) (Z₀ Z₁ Z₂ : Matrix m m ℂ)
    (σ : ℝ) (h₀ : Y₀ * Y₀ = 1) (h₁ : Y₁ * Y₁ = 1) (h₂ : Y₂ * Y₂ = 1)
    (c₀₁ : Commute Y₀ Y₁) (c₀₂ : Commute Y₀ Y₂) (c₁₂ : Commute Y₁ Y₂)
    (hp : Y₀ * Y₁ * Y₂ = σ • 1) :
    symProduct (Y₁ ⊗ₖ Z₁) (Y₂ ⊗ₖ Z₂) = Y₀ ⊗ₖ (σ • symProduct Z₁ Z₂) ∧
    symProduct (Y₀ ⊗ₖ Z₀) (Y₂ ⊗ₖ Z₂) = Y₁ ⊗ₖ (σ • symProduct Z₀ Z₂) ∧
    symProduct (Y₀ ⊗ₖ Z₀) (Y₁ ⊗ₖ Z₁) = Y₂ ⊗ₖ (σ • symProduct Z₀ Z₁) := by
  refine ⟨row_parity_factor _ _ _ _ _ σ h₀ c₁₂ hp, ?_, ?_⟩
  · apply row_parity_factor _ _ _ _ _ σ h₁ c₀₂
    rwa [← c₀₁.eq]
  · apply row_parity_factor _ _ _ _ _ σ h₂ c₀₁
    rwa [← c₀₂.eq, mul_assoc Y₀ Y₂ Y₁,
      ← c₁₂.eq, ← mul_assoc Y₀ Y₁ Y₂]

/-- The phase cancels from the fourth moment and the energy remains on
the original finite-dimensional state. -/
theorem phase_square_bounds (Z W : Matrix m m ℂ) (σ : ℝ) (hσ : σ * σ = 1)
    (hZ : Z.IsHermitian) (hW : W.IsHermitian) (hZ₂ : Z * Z = 1) (hW₂ : W * W = 1) :
    ((σ • symProduct Z W) * (σ • symProduct Z W)) = symProduct Z W ^ 2 ∧
      ((σ • symProduct Z W) * (σ • symProduct Z W)) ≤ 1 := by
  have he : (σ • symProduct Z W) * (σ • symProduct Z W) = symProduct Z W ^ 2 := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hσ, one_smul, pow_two]
  exact ⟨he, he ▸ (symProduct_square_bounds Z W hZ hW hZ₂ hW₂).2⟩

end Papers.LowTotalDegree.BCSHalting.ComparisonOperatorCauchy
