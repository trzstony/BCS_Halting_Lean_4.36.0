module

public import Papers.LowTotalDegree.BCSHalting.ALTActualHighLineMoment
import Mathlib.Tactic

/-! The high-line uniqueness obstruction for either orientation and for
unit-normalized spectral vectors in the actual physical rectangles. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTActualHighLineBoth

open Matrix Round ALTFiniteExpandingPartition ALTActualHighLineMoment ALTActualAllBadEdges
open ALTMatrixSmoothing ALTTraceCoverage ALTSpectralRankTrace
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

variable {d k : Type} [Fintype d] [DecidableEq d] [Nonempty d] [Fintype k] [Nonempty k]
local notation "M" => Matrix d d ℂ

theorem high_orthogonal_eigenvectors_impossible (U : k → unitary M)
    (gap edit : ℝ) (hgap : gap ≤ 1) (D : ExpandingPartition U gap edit)
    (i j : Fin D.kept ⊕ Fin D.discarded) (hi : D.block i ≠ 0) (hj : D.block j ≠ 0)
    (N : ℕ) (a b : M) (haL : D.block i * a = a) (haR : a * D.block j = a)
    (hbL : D.block i * b = b) (hbR : b * D.block j = b)
    (hOrth : (aᴴ * b).trace = 0) (ha : ‖a‖ ^ 2 = ((max (D.block i).rank (D.block j).rank : ℕ) : ℝ))
    (hb : ‖b‖ ^ 2 = ((max (D.block i).rank (D.block j).rank : ℕ) : ℝ))
    (ρ lam μ : ℝ) (hρ : 0 ≤ ρ) (hSmall : ρ ≤ 1 / 4096)
    (hσ : Real.sqrt ((1 - gap) ^ N) ≤ ρ ^ 4) (hLam : 1 - ρ ≤ lam) (hMu : 1 - ρ ≤ μ)
    (hA : (transition D.units ^ N) a = lam • a)
    (hB : (transition D.units ^ N) b = μ • b) : False := by
  by_cases h : (D.block j).rank ≤ (D.block i).rank
  · rw [max_eq_left h] at ha hb
    exact actual_high_orthogonal_impossible U gap edit hgap D i j hi hj N a b haL haR hbL hbR
      hOrth h ha hb ρ lam μ hρ hSmall hσ hLam hMu hA hB
  · have h' := (lt_of_not_ge h).le
    rw [max_eq_right h'] at ha hb
    have hOrth' : ((aᴴ)ᴴ * bᴴ).trace = 0 := by
      rw [Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]
      simpa only [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, star_zero] using congrArg star hOrth
    have haL' : D.block j * aᴴ = aᴴ := by
      simpa only [Matrix.conjTranspose_mul, (D.block_projection j).1] using
        congrArg Matrix.conjTranspose haR
    have haR' : aᴴ * D.block i = aᴴ := by
      simpa only [Matrix.conjTranspose_mul, (D.block_projection i).1] using
        congrArg Matrix.conjTranspose haL
    have hbL' : D.block j * bᴴ = bᴴ := by
      simpa only [Matrix.conjTranspose_mul, (D.block_projection j).1] using
        congrArg Matrix.conjTranspose hbR
    have hbR' : bᴴ * D.block i = bᴴ := by
      simpa only [Matrix.conjTranspose_mul, (D.block_projection i).1] using
        congrArg Matrix.conjTranspose hbL
    have hA' : (transition D.units ^ N) aᴴ = lam • aᴴ := by
      rw [power_adj, hA, Matrix.conjTranspose_smul, star_trivial]
    have hB' : (transition D.units ^ N) bᴴ = μ • bᴴ := by
      rw [power_adj, hB, Matrix.conjTranspose_smul, star_trivial]
    exact actual_high_orthogonal_impossible U gap edit hgap D j i hj hi N aᴴ bᴴ
      haL' haR' hbL' hbR' hOrth' h'
      (by simpa only [Matrix.frobenius_norm_conjTranspose] using ha)
      (by simpa only [Matrix.frobenius_norm_conjTranspose] using hb)
      ρ lam μ hρ hSmall hσ hLam hMu hA' hB'

theorem high_unit_orthogonal_impossible (U : k → unitary M)
    (gap edit : ℝ) (hgap : gap ≤ 1) (D : ExpandingPartition U gap edit)
    (i j : Fin D.kept ⊕ Fin D.discarded) (hi : D.block i ≠ 0) (hj : D.block j ≠ 0)
    (N : ℕ) (a b : M) (haL : D.block i * a = a) (haR : a * D.block j = a)
    (hbL : D.block i * b = b) (hbR : b * D.block j = b)
    (hOrth : (aᴴ * b).trace = 0) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (ρ lam μ : ℝ) (hρ : 0 ≤ ρ) (hSmall : ρ ≤ 1 / 4096)
    (hσ : Real.sqrt ((1 - gap) ^ N) ≤ ρ ^ 4) (hLam : 1 - ρ ≤ lam) (hMu : 1 - ρ ≤ μ)
    (hA : (transition D.units ^ N) a = lam • a)
    (hB : (transition D.units ^ N) b = μ • b) : False := by
  let m : ℝ := ((max (D.block i).rank (D.block j).rank : ℕ) : ℝ)
  let t := √m
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t ^ 2 = m := Real.sq_sqrt (by dsimp [m]; positivity)
  have haL' : D.block i * (t • a) = t • a := by rw [mul_smul_comm, haL]
  have haR' : (t • a) * D.block j = t • a := by rw [smul_mul_assoc, haR]
  have hbL' : D.block i * (t • b) = t • b := by rw [mul_smul_comm, hbL]
  have hbR' : (t • b) * D.block j = t • b := by rw [smul_mul_assoc, hbR]
  have hOrth' : (((t • a)ᴴ) * (t • b)).trace = 0 := by
    rw [Matrix.conjTranspose_smul, star_trivial, smul_mul_assoc, mul_smul_comm,
      smul_smul, Matrix.trace_smul, hOrth, smul_zero]
  have hNorm (X : M) (hX : ‖X‖ = 1) : ‖t • X‖ ^ 2 = m := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, hX, mul_one, ht2]
  have hEig (X : M) (x : ℝ) (hx : (transition D.units ^ N) X = x • X) :
      (transition D.units ^ N) (t • X) = x • (t • X) := by
    let F := (transition D.units ^ N).restrictScalars ℝ
    change F (t • X) = x • (t • X)
    rw [map_smul, show F X = x • X from hx, smul_smul, smul_smul, mul_comm t x]
  exact high_orthogonal_eigenvectors_impossible U gap edit hgap D i j hi hj N
    (t • a) (t • b) haL' haR' hbL' hbR' hOrth' (hNorm a ha) (hNorm b hb)
    ρ lam μ hρ hSmall hσ hLam hMu (hEig a lam hA) (hEig b μ hB)

end Papers.LowTotalDegree.BCSHalting.ALTActualHighLineBoth
