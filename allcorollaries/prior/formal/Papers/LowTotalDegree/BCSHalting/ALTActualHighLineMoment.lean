module

public import Papers.LowTotalDegree.BCSHalting.ALTActualHighLineUniqueness
public import Papers.LowTotalDegree.BCSHalting.ALTActualSchwarz
import Mathlib.Tactic

/-! Actual high-mode moment/rank estimates and the physical rounded
inputs for the high-line uniqueness and transitivity arguments. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTActualHighLineMoment

open Matrix Round ALTFiniteExpandingPartition ALTMatrixSmoothing ALTActualAllBadEdges
open ALTActualSchwarz ALTActualDiagonalDefect ALTActualHighLineUniqueness
open ALTReconstructRank ALTReconstructMoment ALTReconstructHighConstants
open ALTProjectionThreshold ALTCompletedRectangularPolar ALTSignedMatrixFamily
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

variable {d k : Type} [Fintype d] [DecidableEq d] [Nonempty d] [Fintype k] [Nonempty k]
local notation "M" => Matrix d d ℂ

theorem larger_right_high_moment (U : k → unitary M) (gap edit : ℝ) (hgap : gap ≤ 1)
    (D : ExpandingPartition U gap edit) (i j : Fin D.kept ⊕ Fin D.discarded)
    (hj : D.block j ≠ 0) (N : ℕ) (v : M) (hl : D.block i * v = v) (hr : v * D.block j = v)
    (hDim : (D.block i).rank ≤ (D.block j).rank)
    (hNorm : ‖v‖ ^ 2 = ((D.block j).rank : ℝ))
    (lam ρ : ℝ) (hρ : 0 ≤ ρ) (hSmall : ρ ≤ 1 / 8)
    (hσ : Real.sqrt ((1 - gap) ^ N) ≤ ρ ^ 4) (hLam : 1 - ρ ≤ lam)
    (hEig : (transition D.units ^ N) v = lam • v) :
    (1 - 3 * ρ) * ((D.block j).rank : ℝ) ≤ (D.block i).rank ∧
      ‖vᴴ * v‖ ^ 2 ≤ (1 + 6 * ρ) * ((D.block j).rank : ℝ) := by
  let F := transition D.units ^ N
  let p := D.block i
  let q := D.block j
  let A := vᴴ * v
  let σ := Real.sqrt ((1 - gap) ^ N)
  have hQ := D.block_projection j
  have hqPos : (0 : ℝ) < q.rank := by
    have ht := ALTMaximalBadFamily.trace_ge_one ⟨hQ.1, hQ.2⟩ hj
    exact zero_lt_one.trans_le
      (ht.trans_eq (ALTSpectralRankTrace.rank_proj_trace q hQ.1 hQ.2).symm)
  have hq : (q.rank : ℂ) ≠ 0 := by
    exact_mod_cast (show q.rank ≠ 0 by exact_mod_cast hqPos.ne')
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
  have hM := rectangular_fourth_moment v q (F A) lam σ hr hSchwarz hScalar
  rw [hNorm] at hM
  have hRatio := rectangular_rank_ratio v p q (F A) lam σ hl hr hSchwarz hScalar
    (by rwa [max_eq_right hDim]) (by rw [max_eq_right hDim]; exact_mod_cast hqPos)
  rw [min_eq_left hDim, max_eq_right hDim] at hRatio
  exact high_dimension_moment lam ρ σ q.rank p.rank (‖A‖ ^ 2)
    hρ hSmall hσ hLam hqPos hRatio hM

omit [Nonempty d] in
theorem norm_gram_adjoint_swap (v : M) : ‖v * vᴴ‖ ^ 2 = ‖vᴴ * v‖ ^ 2 := by
  rw [frobenius_sq_trace, frobenius_sq_trace,
    (Matrix.posSemidef_self_mul_conjTranspose v).isHermitian.eq,
    (Matrix.posSemidef_conjTranspose_mul_self v).isHermitian.eq]
  have he : ((v * vᴴ) * (v * vᴴ)).trace = ((vᴴ * v) * (vᴴ * v)).trace := by
    rw [← Matrix.mul_assoc (v * vᴴ) v vᴴ, Matrix.trace_mul_comm _ vᴴ]
    simp only [Matrix.mul_assoc]
  exact congrArg Complex.re he

theorem high_rounded_witness (U : k → unitary M) (gap edit : ℝ) (hgap : gap ≤ 1)
    (D : ExpandingPartition U gap edit) (i j : Fin D.kept ⊕ Fin D.discarded)
    (hi : D.block i ≠ 0) (N : ℕ) (v : M) (hl : D.block i * v = v) (hr : v * D.block j = v)
    (hDim : (D.block j).rank ≤ (D.block i).rank)
    (hNorm : ‖v‖ ^ 2 = ((D.block i).rank : ℝ))
    (lam ρ : ℝ) (hρ : 0 ≤ ρ) (hSmall : ρ ≤ 1 / 8)
    (hσ : Real.sqrt ((1 - gap) ^ N) ≤ ρ ^ 4) (hLam : 1 - ρ ≤ lam)
    (hEig : (transition D.units ^ N) v = lam • v) :
    (1 - 3 * ρ) * ((D.block i).rank : ℝ) ≤ (D.block j).rank ∧
      ∃ Z : M, Contraction Z ∧ Zᴴ * Z = D.block j ∧ D.block i * Z = Z ∧
        ‖Z - v‖ ^ 2 ≤ 6 * ρ * ((D.block i).rank : ℝ) := by
  have hl' : D.block j * vᴴ = vᴴ := by
    simpa only [Matrix.conjTranspose_mul, (D.block_projection j).1] using
      congrArg Matrix.conjTranspose hr
  have hr' : vᴴ * D.block i = vᴴ := by
    simpa only [Matrix.conjTranspose_mul, (D.block_projection i).1] using
      congrArg Matrix.conjTranspose hl
  have hEig' : (transition D.units ^ N) vᴴ = lam • vᴴ := by
    rw [power_adj, hEig, Matrix.conjTranspose_smul, star_trivial]
  obtain ⟨hRank, hMom⟩ := larger_right_high_moment U gap edit hgap D j i hi N vᴴ hl' hr'
    hDim (by simpa only [Matrix.frobenius_norm_conjTranspose] using hNorm)
    lam ρ hρ hSmall hσ hLam hEig'
  rw [Matrix.conjTranspose_conjTranspose, norm_gram_adjoint_swap] at hMom
  obtain ⟨Z, hZ, hZg, hZp, hErr⟩ := completed_rectangular_polar v (D.block i) (D.block j)
    (D.block_projection i) (D.block_projection j) hl hr hDim
  refine ⟨hRank, Z, hZ, hZg, hZp, ?_⟩
  rw [norm_sub_rev]
  apply hErr.trans
  rw [hNorm]
  have hDim' : ((D.block j).rank : ℝ) ≤ ((D.block i).rank : ℝ) := by exact_mod_cast hDim
  nlinarith only [hMom, hDim']

theorem actual_high_orthogonal_impossible (U : k → unitary M) (gap edit : ℝ) (hgap : gap ≤ 1)
    (D : ExpandingPartition U gap edit) (i j : Fin D.kept ⊕ Fin D.discarded)
    (hi : D.block i ≠ 0) (hj : D.block j ≠ 0) (N : ℕ)
    (a b : M) (haL : D.block i * a = a) (haR : a * D.block j = a)
    (hbL : D.block i * b = b) (hbR : b * D.block j = b)
    (hOrth : (aᴴ * b).trace = 0) (hDim : (D.block j).rank ≤ (D.block i).rank)
    (ha : ‖a‖ ^ 2 = ((D.block i).rank : ℝ)) (hb : ‖b‖ ^ 2 = ((D.block i).rank : ℝ))
    (ρ lam μ : ℝ) (hρ : 0 ≤ ρ) (hSmall : ρ ≤ 1 / 4096)
    (hσ : Real.sqrt ((1 - gap) ^ N) ≤ ρ ^ 4) (hLam : 1 - ρ ≤ lam) (hMu : 1 - ρ ≤ μ)
    (hA : (transition D.units ^ N) a = lam • a)
    (hB : (transition D.units ^ N) b = μ • b) : False := by
  have hSmall' : ρ ≤ 1 / 8 := by linarith
  obtain ⟨hRank, u, _, hu, hLu, hErru⟩ := high_rounded_witness U gap edit hgap D i j hi N
    a haL haR hDim ha lam ρ hρ hSmall' hσ hLam hA
  obtain ⟨_, z, _, hz, hLz, hErrz⟩ := high_rounded_witness U gap edit hgap D i j hi N
    b hbL hbR hDim hb μ ρ hρ hSmall' hσ hMu hB
  exact rounded_high_line_contradiction U gap edit hgap D i j hj N ρ hρ hSmall hσ hDim
    hRank a b u z hOrth ha hb hu hz hLu hLz hErru hErrz lam μ hLam hMu hA hB

end Papers.LowTotalDegree.BCSHalting.ALTActualHighLineMoment
