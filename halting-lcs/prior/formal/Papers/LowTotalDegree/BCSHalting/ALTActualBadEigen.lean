module

public import Papers.LowTotalDegree.BCSHalting.ALTBadEigenWitness
public import Papers.LowTotalDegree.BCSHalting.ALTActualSchwarz
public import Papers.LowTotalDegree.BCSHalting.ALTActualDiagonalDefect
import Mathlib.Tactic

/-! Actual local bad-rectangle witnesses for the smoothing powers. The
orientation puts the larger-rank block on the right, so the normalized
Gram matrix has scalar expectation exactly that block identity. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTActualBadEigen

open Matrix Round ALTFiniteExpandingPartition ALTActualSchwarz ALTActualDiagonalDefect
open ALTActualSymmetricPower ALTBadEigenWitness ALTMatrixSmoothing ALTProjectionThreshold
open ALTSignedMatrixFamily
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

variable {d k : Type} [Fintype d] [DecidableEq d] [Nonempty d] [Fintype k] [Nonempty k]
local notation "M" => Matrix d d ℂ

theorem actual_bad_eigen_witness (U : k → unitary M) (gap edit : ℝ) (hgap : gap ≤ 1)
    (D : ExpandingPartition U gap edit) (i j : Fin D.kept ⊕ Fin D.discarded)
    (hj : D.block j ≠ 0) (N : ℕ)
    (v : M) (hv : v ≠ 0) (hl : D.block i * v = v) (hr : v * D.block j = v)
    (hNorm : ‖v‖ ^ 2 = ((D.block j).rank : ℝ))
    (lam ρ : ℝ) (hρ : 0 < ρ) (hLam : ρ ≤ |lam|) (hOne : ρ ≤ 1 - lam)
    (hHalf : lam ^ 2 / 2 ≤ lam ^ 2 - Real.sqrt ((1 - gap) ^ N))
    (hEig : (transition D.units ^ N) v = lam • v) :
    ∃ B : M, Contraction B ∧ D.block i * B = B ∧ B * D.block j = B ∧
      ((D.block j).rank : ℝ) * ρ ^ 6 / 32 ≤
        ‖(transition D.units ^ N) ((transition D.units ^ N) B) - (transition D.units ^ N) B‖ ^ 2 :=
      by
  let F := transition D.units ^ N
  let q := D.block j
  let A := vᴴ * v
  let σ := Real.sqrt ((1 - gap) ^ N)
  have hQ := D.block_projection j
  have hq : (q.rank : ℂ) ≠ 0 := by
    have ht := ALTMaximalBadFamily.trace_ge_one ⟨hQ.1, hQ.2⟩ hj
    change 1 ≤ ALTTraceCoverage.traceR q at ht
    rw [← ALTSpectralRankTrace.rank_proj_trace q hQ.1 hQ.2] at ht
    exact_mod_cast (show q.rank ≠ 0 by exact_mod_cast (ne_of_gt (zero_lt_one.trans_le ht)))
  have hSchwarz : lam ^ 2 • A ≤ F A := by
    have h := power_schwarz D.units N v
    rw [hEig, Matrix.conjTranspose_smul, star_trivial, smul_mul_assoc, mul_smul_comm, smul_smul,
      ← pow_two] at h
    exact h
  have hCr : A * q = A := by rw [Matrix.mul_assoc, hr]
  have hCl : q * A = A := by
    have h' : q * vᴴ = vᴴ := by
      simpa only [Matrix.conjTranspose_mul, hQ.1] using congrArg Matrix.conjTranspose hr
    rw [← Matrix.mul_assoc, h']
  have hTr : A.trace = (q.rank : ℂ) := by
    apply Complex.ext
    · exact (frobenius_sq_trace v).symm.trans hNorm
    · simpa only [Complex.natCast_im] using
        psd_trace_im (Matrix.posSemidef_conjTranspose_mul_self v)
  have hScalar : ‖F A - q‖ ≤ σ * ‖A‖ := by
    have h := scalar_operator_decay U gap edit hgap D j hj A hCl hCr N
    change ‖F A - (A.trace / (q.rank : ℂ)) • q‖ ≤ σ * ‖A‖ at h
    rwa [hTr, div_self hq, one_smul] at h
  have hMoment := ALTReconstructMoment.rectangular_fourth_moment v q (F A)
    lam σ hr hSchwarz hScalar
  rw [← hNorm]
  exact bad_eigen_witness F v (D.block i) q (D.block_projection i) hQ hl hr lam σ ρ hv hρ
    hLam hOne hHalf hMoment (smoothing_trace_symmetric D.units N) hEig

end Papers.LowTotalDegree.BCSHalting.ALTActualBadEigen
