module

public import Papers.LowTotalDegree.BCSHalting.ALTReconstructRank
public import Papers.LowTotalDegree.BCSHalting.ALTOrthogonalPieces
import Mathlib.Tactic

/-! Quantitative high-eigenvalue dimension/moment estimates and the
subprojection overlap used for uniqueness and transitivity. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTReconstructHighConstants

open Matrix Round ALTTraceCoverage ALTSpectralRankTrace
open scoped Matrix.Norms.Frobenius ComplexOrder MatrixOrder

theorem high_dimension_moment (lam ρ σ M t K : ℝ) (hρ : 0 ≤ ρ) (hSmall : ρ ≤ 1 / 8)
    (hσ : σ ≤ ρ ^ 4) (hLam : 1 - ρ ≤ lam) (hM : 0 < M)
    (hRatio : lam ^ 2 - σ ≤ t / M) (hMoment : (lam ^ 2 - σ) * K ≤ M) :
    (1 - 3 * ρ) * M ≤ t ∧ K ≤ (1 + 6 * ρ) * M := by
  have hρ' : ρ ≤ 1 := by linarith
  have hσ' : σ ≤ ρ := hσ.trans (by
    simpa only [pow_one] using (pow_le_pow_of_le_one hρ hρ'
      (show (1 : ℕ) ≤ 4 by decide)))
  have hLam₂ : (1 - ρ) ^ 2 ≤ lam ^ 2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr hρ') hLam 2
  have hLower : 1 - 3 * ρ ≤ lam ^ 2 - σ := by
    nlinarith only [hLam₂, hσ', sq_nonneg ρ]
  have hPos : 0 < lam ^ 2 - σ := by linarith only [hLower, hSmall]
  refine ⟨(le_div_iff₀ hM).mp (hLower.trans hRatio), ?_⟩
  have hMul : 1 ≤ (lam ^ 2 - σ) * (1 + 6 * ρ) := by
    calc
      _ ≤ (1 - 3 * ρ) * (1 + 6 * ρ) := by
        have h : 0 ≤ ρ * ((1 / 8 : ℝ) - ρ) := mul_nonneg hρ (sub_nonneg.mpr hSmall)
        nlinarith only [h, hρ]
      _ ≤ _ := mul_le_mul_of_nonneg_right hLower (by positivity)
  apply le_of_mul_le_mul_left (a := lam ^ 2 - σ) _ hPos
  calc
    _ ≤ M := hMoment
    _ ≤ ((lam ^ 2 - σ) * (1 + 6 * ρ)) * M := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hMul hM.le
    _ = _ := by ring

variable {d : Type} [Fintype d] [DecidableEq d]
local notation "Mat" => Matrix d d ℂ

omit [DecidableEq d] in
theorem subprojection_overlap (e p q : Mat) (he : IsProj e) (hp : IsProj p) (hq : IsProj q)
    (hQ : q ≤ e) (hPe : p * e = p) :
    (p.rank : ℝ) + q.rank - e.rank ≤ traceR (p * q) := by
  classical
  have hSub : (e - q).PosSemidef := Matrix.le_iff.mp hQ
  have hp1 : p ≤ 1 := Matrix.le_iff.mpr hp.one_sub.posSemidef
  have h := traceR_effect_upper (e - q) p hSub hp1
  unfold traceR at h ⊢
  rw [Matrix.mul_sub, hPe, Matrix.trace_sub, Matrix.trace_sub,
    Complex.sub_re, Complex.sub_re] at h
  have hTrE : e.trace.re = (e.rank : ℝ) := (rank_proj_trace e he.1 he.2).symm
  have hTrP : p.trace.re = (p.rank : ℝ) := (rank_proj_trace p hp.1 hp.2).symm
  have hTrQ : q.trace.re = (q.rank : ℝ) := (rank_proj_trace q hq.1 hq.2).symm
  rw [hTrE, hTrP, hTrQ] at h
  linarith only [h]

end Papers.LowTotalDegree.BCSHalting.ALTReconstructHighConstants
