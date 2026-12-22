module

public import Papers.LowTotalDegree.BCSHalting.BaseStrategyRows
public import Papers.LowTotalDegree.BCSHalting.BaseSchmidtCommutator
public import Papers.LowTotalDegree.BCSHalting.SlofstraSixRows
import Mathlib.Tactic

/-! The diagonal-Schmidt strategy's actual measured mismatch is exactly
one quarter of the squared weighted operator error. Alice's operator is
transposed in the matrix picture. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.BaseSchmidtMismatch

open Matrix Finset WithLp SlofstraSixRows QuantumParallelRepetition
open scoped BigOperators ComplexOrder Kronecker Matrix.Norms.Frobenius InnerProductSpace

variable {n : Type} [Fintype n] [DecidableEq n]

def weight (lam : n → ℝ) : Matrix n n ℂ := Matrix.diagonal (fun i => (lam i : ℂ))

omit [Fintype n] in
theorem weight_hermitian (lam : n → ℝ) : (weight lam)ᴴ = weight lam := by
  rw [weight, Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  simp

theorem weight_trace_sq (lam : n → ℝ) :
    (Matrix.trace (weight lam * weight lam)).re = ∑ i, lam i ^ 2 := by
  rw [weight, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, pow_two]

/-- Correlation of the bipartite diagonal Schmidt vector, expressed as a
matrix trace in the bases used in the compiler's spectral extraction. -/
theorem diagonal_correlation (lam : n → ℝ) (A B : Matrix n n ℂ) :
    quadraticExpectation (Matrix.toEuclideanCLM (n := n × n) (𝕜 := ℂ) (A ⊗ₖ B))
      (diagonalSchmidtState lam) =
        (Matrix.trace (weight lam * B * weight lam * A.transpose)).re := by
  rw [diagonalSchmidtState_eq_vec]
  have he : Matrix.toEuclideanCLM (n := n × n) (𝕜 := ℂ) (A ⊗ₖ B)
      (toLp 2 (Matrix.vec (weight lam))) =
      toLp 2 (Matrix.vec (B * weight lam * A.transpose)) := by
    apply WithLp.ofLp_injective
    exact Matrix.kronecker_mulVec_vec B (weight lam) A
  change (inner ℂ (toLp 2 (Matrix.vec (weight lam)))
      (Matrix.toEuclideanCLM (n := n × n) (𝕜 := ℂ) (A ⊗ₖ B)
        (toLp 2 (Matrix.vec (weight lam))))).re = _
  rw [he, matrixVectorization_inner, weight_hermitian, ← Matrix.mul_assoc, ← Matrix.mul_assoc]

/-- For reflections, moving Alice's transpose across the Schmidt diagonal
has defect exactly (2-2) times the correlation. -/
theorem weighted_sq_eq_two_sub (lam : n → ℝ) (hnorm : ∑ i, lam i ^ 2 = 1)
    (A B : Matrix n n ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hA₂ : A * A = 1) (hB₂ : B * B = 1) :
    ‖B * weight lam - weight lam * A.transpose‖ ^ 2 =
      2 - 2 * (Matrix.trace (weight lam * B * weight lam * A.transpose)).re := by
  let D := weight lam
  let C := A.transpose
  have hD : Dᴴ = D := weight_hermitian lam
  have hC : Cᴴ = C := hA.transpose.eq
  have hC₂ : C * C = 1 := by dsimp [C]; rw [← Matrix.transpose_mul, hA₂, Matrix.transpose_one]
  have hTr : (Matrix.trace (D * D)).re = 1 := (weight_trace_sq lam).trans hnorm
  have h₁ : (D * B) * (B * D) = D * D := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc B, hB₂, one_mul]
  have h₂ : Matrix.trace ((C * D) * (D * C)) = Matrix.trace (D * D) := by
    calc
      _ = Matrix.trace (C * (D * D) * C) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (C * C * (D * D)) := by rw [Matrix.trace_mul_cycle]
      _ = _ := by rw [hC₂, one_mul]
  have h₃ : Matrix.trace ((C * D) * (B * D)) = Matrix.trace (D * B * D * C) := by
    rw [Matrix.mul_assoc]
    conv_lhs => rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h₄ : (D * B) * (D * C) = D * B * D * C := by simp only [Matrix.mul_assoc]
  let E := B * D - D * C
  change ‖E‖ ^ 2 = 2 - 2 * (Matrix.trace (D * B * D * C)).re
  have he : 0 ≤ (Matrix.trace (Eᴴ * E)).re :=
    (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self E).trace_nonneg).1
  rw [frobenius_eq_sqrt_trace, Real.sq_sqrt he]
  dsimp only [E]
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hD, hC, hB.eq]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, h₁, h₂, h₃, h₄, hTr]
  ring

variable {X V : Type} [Fintype X] [Fintype V] [DecidableEq V] [Nonempty X]

set_option backward.isDefEq.respectTransparency false in
/-- A strategy already in diagonal Schmidt bases obeys precisely the
per-incidence weighted mismatch formula ( |X D - D Y|_F^2 = 4p_{ij}). -/
theorem weighted_mismatch (D : BaseGame.Layout X V)
    (PA : X → POVM (V → Bool) n) (PB : V → POVM Bool n) (lam : n → ℝ)
    (hnorm : ‖diagonalSchmidtState lam‖ = 1)
    (hPA : ∀ x a, (PA x).effect a * (PA x).effect a = (PA x).effect a)
    (hPB : ∀ j b, (PB j).effect b * (PB j).effect b = (PB j).effect b) (x : X) (j : V) :
    let S := pureVectorStrategy (BaseGame.game D) (diagonalSchmidtState lam) hnorm PA PB
    let A : Matrix n n ℂ := BaseStrategyRows.aliceObs D S x j
    let B : Matrix n n ℂ := BaseStrategyRows.bobObs D S j
    ‖B * weight lam - weight lam * A.transpose‖ ^ 2 = 4 * BaseStrategyRows.mismatched D S x j := by
  dsimp only
  let S := pureVectorStrategy (BaseGame.game D) (diagonalSchmidtState lam) hnorm PA PB
  let A : Matrix n n ℂ := BaseStrategyRows.aliceObs D S x j
  let B : Matrix n n ℂ := BaseStrategyRows.bobObs D S j
  have hS : GameDilation.IsProjective S := ⟨hPA, hPB⟩
  have hsum : ∑ i, lam i ^ 2 = 1 := by
    rw [← diagonalSchmidtState_norm_sq, hnorm, one_pow]
  have hcorr := BaseStrategyRows.incidence_correlation D S x j
  have hh : ComparisonOperatorCauchy.expect S.state (A ⊗ₖ B) =
      (Matrix.trace (weight lam * B * weight lam * A.transpose)).re := by
    exact (pureDensityMatrix_trace_mul (diagonalSchmidtState lam) hnorm (A ⊗ₖ B)).trans
      (diagonal_correlation lam A B)
  change ‖B * weight lam - weight lam * A.transpose‖ ^ 2 = _
  rw [weighted_sq_eq_two_sub lam hsum A B (BaseStrategyRows.aliceObs_selfAdjoint D S x j)
    (BaseStrategyRows.bobObs_selfAdjoint D S j) (BaseStrategyRows.aliceObs_involutive D S hS x j)
    (BaseStrategyRows.bobObs_involutive D S hS j), ← hh]
  linarith only [hcorr]

end Papers.LowTotalDegree.BCSHalting.BaseSchmidtMismatch
