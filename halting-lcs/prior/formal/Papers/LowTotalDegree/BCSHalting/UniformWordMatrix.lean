module

public import Papers.LowTotalDegree.BCSHalting.UniformWordProjections

/-! Instantiate the signed block argument with the actual matrix commutators. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.UniformWordMatrix

open Matrix Finset EffectiveMatrixSOS UniformWordProjections
open scoped BigOperators ComplexOrder Matrix.Norms.Frobenius

variable {n Y G S : Type} [Fintype n] [DecidableEq n] [Fintype Y] [Fintype G] [Fintype S]

def adDifference (U : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun X := U * X - X * U
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul]; abel
  map_smul' a X := by simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub, RingHom.id_apply]

noncomputable def derivative (U : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℝ] HS n :=
  (normalizedVec.comp (adDifference U)).restrictScalars ℝ

theorem norm_derivative (U X : Matrix n n ℂ) :
    ‖derivative U X‖ = ‖U * X - X * U‖ / Real.sqrt (Fintype.card n : ℝ) :=
  norm_normalizedVec _

theorem norm_derivative_eq_conjugation (U : unitary (Matrix n n ℂ)) (X : Matrix n n ℂ) :
    ‖derivative (U : Matrix n n ℂ) X‖ =
      ‖normalizedVec (conjugate U X - X)‖ := by
  rw [norm_derivative, norm_normalizedVec]
  congr 1
  let A : Matrix n n ℂ := U
  have h : A * Aᴴ = 1 := Unitary.coe_mul_star_self U
  have he : conjugate U X - X = (A * X - X * A) * Aᴴ := by
    change A * X * Aᴴ - X = _
    simp only [Matrix.sub_mul, mul_assoc, h, Matrix.mul_one]
  rw [he]
  exact (SlofstraSixRows.frobenius_mul_unitary (star U) _).symm

/-- No factor involving the number of blocks occurs in the additive slack.
The tested SOS inequalities may be chosen independently for the words,
yet the maxima are taken simultaneously over the entire partition. -/
theorem worst_matrix_word [Nonempty G] {q : Y → Matrix n n ℂ} (hq : Partition q)
    (U : G → unitary (Matrix n n ℂ)) (V : S → unitary (Matrix n n ℂ)) (C β : ℝ)
    (h : ∀ g X, (1 - Xᴴ * X).PosSemidef → (1 - X * Xᴴ).PosSemidef →
      ‖derivative (U g : Matrix n n ℂ) X‖ ^ 2 ≤
        C * (∑ s, ‖derivative (V s : Matrix n n ℂ) X‖ ^ 2) + β) :
    ∃ pick : Y → G,
      (∀ y g, ‖derivative (U g : Matrix n n ℂ) (q y)‖ ^ 2 ≤
        ‖derivative (U (pick y) : Matrix n n ℂ) (q y)‖ ^ 2) ∧
      (∑ y, ‖derivative (U (pick y) : Matrix n n ℂ) (q y)‖ ^ 2) ≤
        C * (∑ s, ∑ y, ‖derivative (V s : Matrix n n ℂ) (q y)‖ ^ 2) +
          (Fintype.card G : ℝ) * β := by
  apply UniformWordSigns.exists_maximizing_bound _ _ _ C β
  intro pick g σ
  obtain ⟨h₀, h₁⟩ := selected_contraction hq pick g σ
  exact h g _ h₀ h₁

end Papers.LowTotalDegree.BCSHalting.UniformWordMatrix
