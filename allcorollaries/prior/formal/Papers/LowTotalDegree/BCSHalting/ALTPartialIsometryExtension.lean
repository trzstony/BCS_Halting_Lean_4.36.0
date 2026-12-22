module

public import Papers.LowTotalDegree.BCSHalting.ALTPolarSupport
public import Papers.LowTotalDegree.BCSHalting.ALTLocalPeeling
public import Papers.LowTotalDegree.BCSHalting.ALTCornerGapFrame
import Mathlib.Tactic

/-! Complete a physical polar partial isometry to the rank of the
smaller block using two complement frames. The completion is
orthogonal on both its source and its target. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTPartialIsometryExtension

open Matrix Round ALTOrthogonalPieces ALTSpectralRankTrace ALTLocalPeeling ALTCornerGapFrame
open ALTLowTransport ALTTraceCoverage
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

variable {d : Type} [Fintype d] [DecidableEq d]
local notation "M" => Matrix d d ℂ

omit [DecidableEq d] in
theorem extend_partial_isometry (p q s t W : M) (hp : IsProj p) (hq : IsProj q)
    (hs : IsProj s) (ht : IsProj t) (hSq : s ≤ q) (hTp : t ≤ p)
    (hWs : Wᴴ * W = s) (hWt : W * Wᴴ = t) (hW : W * s = W)
    (hDim : q.rank ≤ p.rank) :
    ∃ Z : M, Zᴴ * Z = q ∧ p * Z = Z ∧ t * (Z - W) = 0 ∧
      (Z - W)ᴴ * (Z - W) = q - s := by
  classical
  let a := q - s
  let b := p - t
  have ha : IsProj a := subproj q s hq hs hSq
  have hb : IsProj b := subproj p t hp ht hTp
  have hDimST : s.rank = t.rank := by
    rw [← hWs, ← hWt, Matrix.rank_conjTranspose_mul_self, Matrix.rank_self_mul_conjTranspose]
  have hDimAB : (a.rank : ℝ) ≤ b.trace.re := by
    rw [rank_proj_trace _ ha.1 ha.2]
    have hp' : p.trace.re = (p.rank : ℝ) := (rank_proj_trace p hp.1 hp.2).symm
    have hq' : q.trace.re = (q.rank : ℝ) := (rank_proj_trace q hq.1 hq.2).symm
    have hs' : s.trace.re = (s.rank : ℝ) := (rank_proj_trace s hs.1 hs.2).symm
    have ht' : t.trace.re = (t.rank : ℝ) := (rank_proj_trace t ht.1 ht.2).symm
    simp only [a, b, traceR, Matrix.trace_sub, Complex.sub_re, hp', hq', hs', ht', hDimST]
    exact sub_le_sub_right (by exact_mod_cast hDim) _
  obtain ⟨E, hE, hEa⟩ := exists_rank_frame a ha
  obtain ⟨D, hD, hDb⟩ := hb.exists_isometry (Fin a.rank)
    (by simpa only [Fintype.card_fin] using hDimAB)
  let C := D * Eᴴ
  have hC : Cᴴ * C = a := by
    unfold C
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc E, ← Matrix.mul_assoc Dᴴ D Eᴴ, hD, Matrix.one_mul, hEa]
  have htp : t * p = t := support_right p t hp ht hTp
  have hpt : p * t = t := support_left p t hp ht hTp
  have htD : t * D = 0 := by
    calc
      _ = t * (b * D) := by rw [hDb]
      _ = 0 := by rw [← Matrix.mul_assoc, show t * b = 0 from by
        rw [Matrix.mul_sub, htp, ht.2, sub_self], Matrix.zero_mul]
  have htC : t * C = 0 := by
    change t * (D * Eᴴ) = 0
    rw [← Matrix.mul_assoc, htD, Matrix.zero_mul]
  have hpd : p * D = D := by
    calc
      _ = p * (b * D) := by rw [hDb]
      _ = D := by rw [← Matrix.mul_assoc, show p * b = b from by
        rw [Matrix.mul_sub, hp.2, hpt], hDb]
  have hpC : p * C = C := by
    change p * (D * Eᴴ) = D * Eᴴ
    rw [← Matrix.mul_assoc, hpd]
  have htW : t * W = W := by rw [← hWt, Matrix.mul_assoc, hWs, hW]
  have hpW : p * W = W := by rw [← htW, ← Matrix.mul_assoc, hpt, htW]
  have hW' : Wᴴ * t = Wᴴ := by
    simpa only [Matrix.conjTranspose_mul, ht.1] using congrArg Matrix.conjTranspose htW
  have hWC : Wᴴ * C = 0 := by
    calc
      _ = (Wᴴ * t) * C := by rw [hW']
      _ = 0 := by rw [Matrix.mul_assoc, htC, Matrix.mul_zero]
  have hCW : Cᴴ * W = 0 := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_zero] using congrArg Matrix.conjTranspose hWC
  refine ⟨W + C, ?_, ?_, ?_, ?_⟩
  · simp only [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, hWC, hCW,
      add_zero, zero_add, hWs, hC]
    dsimp [a]
    abel
  · rw [Matrix.mul_add, hpW, hpC]
  · rw [add_sub_cancel_left, htC]
  · rw [add_sub_cancel_left, hC]

end Papers.LowTotalDegree.BCSHalting.ALTPartialIsometryExtension
