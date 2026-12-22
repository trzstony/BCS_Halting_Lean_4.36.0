module

public import Papers.LowTotalDegree.RevisedTensor.MatrixFraction
public import Papers.LowTotalDegree.Comparison
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

/-! The ordered square-root estimate used both for the weighted check (M5) and for
successive residual supports in partial table prediction. -/

@[expose] public section

namespace Papers.LowTotalDegree.RevisedTensor

open Matrix
open scoped ComplexOrder

variable {I : Type*} [Fintype I]

/-- Order of the positive squares implies order of the positive roots. The matrices
need not commute. Test the identity on an eigenvector of the difference of roots. -/
theorem root_diff_pos {A B : Matrix I I ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (h : (B * B - A * A).PosSemidef) : (B - A).PosSemidef := by
  classical
  let E := B - A
  have hE : E.IsHermitian := hB.isHermitian.sub hA.isHermitian
  refine hE.posSemidef_iff_eigenvalues_nonneg.mpr ?_
  intro i
  let v : I → ℂ := (hE.eigenvectorBasis i).ofLp
  let e : ℝ := hE.eigenvalues i
  have hev : E *ᵥ v = (e : ℂ) • v := by
    dsimp only [v, e]
    rw [hE.mulVec_eigenvectorBasis, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rfl
  have hfact : B * B - A * A = B * E + E * A := by dsimp [E]; noncomm_ring
  have hpair (C : Matrix I I ℂ) : realForm (C * E) v v = e * realForm C v v := by
    simp only [realForm, ← Matrix.mulVec_mulVec, hev, Matrix.mulVec_smul, dotProduct_smul,
      smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hsymm (C : Matrix I I ℂ) (hC : C.IsHermitian) :
      realForm (E * C) v v = realForm (C * E) v v := by
    have h₁ := hE.star_dotProduct_mulVec_comm v (C *ᵥ v)
    have h₃ := congrArg Complex.re h₁
    simp only [Complex.star_def, Complex.conj_re, Matrix.star_mulVec, hC.eq,
      ← Matrix.dotProduct_mulVec] at h₃
    simpa only [realForm, ← Matrix.mulVec_mulVec] using h₃
  have hq : 0 ≤ realForm (B * B - A * A) v v := by
    simpa only [realForm, RCLike.re_to_complex] using h.re_dotProduct_nonneg v
  rw [hfact, show realForm (B * E + E * A) v v =
    realForm (B * E) v v + realForm (E * A) v v by
      simp only [realForm, Matrix.add_mulVec, dotProduct_add, Complex.add_re],
    hsymm A hA.isHermitian, hpair, hpair] at hq
  have hnA : 0 ≤ realForm A v v := by
    simpa only [realForm, RCLike.re_to_complex] using hA.re_dotProduct_nonneg v
  have hnB : 0 ≤ realForm B v v := by
    simpa only [realForm, RCLike.re_to_complex] using hB.re_dotProduct_nonneg v
  by_contra! he
  change e < 0 at he
  have hzero : realForm B v v + realForm A v v = 0 := by
    have ht : 0 ≤ e * (realForm B v v + realForm A v v) := by rwa [mul_add]
    exact le_antisymm (nonpos_of_mul_nonneg_right ht he) (add_nonneg hnB hnA)
  have hdiff : realForm E v v = 0 := by
    change (star v ⬝ᵥ ((B - A) *ᵥ v)).re = 0
    simp only [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
    change realForm B v v - realForm A v v = _
    linarith
  have hv : v ≠ 0 := by
    intro hv
    apply hE.eigenvectorBasis.toBasis.ne_zero i
    apply WithLp.ofLp_injective 2
    simpa [v] using hv
  have hnorm : 0 < (star v ⬝ᵥ v).re := by
    exact (Complex.pos_iff.mp (dotProduct_star_self_pos_iff.mpr hv)).1
  have hval : realForm E v v = e * (star v ⬝ᵥ v).re := by
    simp only [realForm, hev, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  have hn := mul_neg_of_neg_of_pos he hnorm
  linarith

/-- The squared Hilbert–Schmidt distance of the roots is bounded by their squares'
trace difference. Written as a trace identity so this applies to all finite sizes. -/
theorem root_change_trace {A B : Matrix I I ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (h : (B * B - A * A).PosSemidef) :
    ((B - A)ᴴ * (B - A)).trace.re ≤ (B * B - A * A).trace.re := by
  rw [(hB.isHermitian.sub hA.isHermitian).eq]
  have hp := Comparison.re_trace_mul_nonneg hA (root_diff_pos hA hB h)
  have he :
      B * B - A * A - (B - A) * (B - A) = A * (B - A) + (B - A) * A := by noncomm_ring
  have ht := congrArg (fun M : Matrix I I ℂ => M.trace.re) he
  simp only [Matrix.trace_sub, Matrix.trace_add, Complex.sub_re, Complex.add_re] at ht
  rw [Matrix.trace_mul_comm (B - A) A] at ht
  simp only [Matrix.trace_sub, Complex.sub_re]
  linarith

end Papers.LowTotalDegree.RevisedTensor
