import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false
namespace HaltingLCS.NativeRevisionConsequencesTraceCore
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {N : Type} [Fintype N] [DecidableEq N]
local notation "Mat" => Matrix N N ℂ

theorem contraction_gram (A : Mat) (h : ‖A‖ ≤ 1) : Aᴴ * A ≤ 1 := by
  apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg A)).mp
  change ‖Aᴴ * A‖ ≤ 1
  rw [Matrix.l2_opNorm_conjTranspose_mul_self, ← pow_two]
  exact pow_le_one₀ (norm_nonneg _) h

theorem contraction_gram_right (A : Mat) (h : ‖A‖ ≤ 1) : A * Aᴴ ≤ 1 := by
  have h' : ‖Aᴴ‖ ≤ 1 := by
    change ‖star A‖ ≤ 1
    rwa [norm_star]
  simpa only [conjTranspose_conjTranspose] using contraction_gram Aᴴ h'

theorem Gram_transpose_le (A : Mat) (h : Aᴴ * A ≤ 1) :
    ((Aᴴ)ᵀ)ᴴ * (Aᴴ)ᵀ ≤ 1 := by
  apply Matrix.le_iff.mpr
  have h' : (1 - Aᴴ * A).PosSemidef := Matrix.le_iff.mp h
  have hh : (1 - Aᴴ * A)ᵀ = 1 - ((Aᴴ)ᵀ)ᴴ * (Aᴴ)ᵀ := by
    rw [transpose_sub, transpose_one, transpose_mul,
      ← conjTranspose_transpose_eq_transpose_conjTranspose, conjTranspose_conjTranspose]
  rw [← hh]
  exact h'.transpose

omit [DecidableEq N] in
theorem Gram_transpose_eq (A : Mat) :
    ((Aᴴ)ᵀ)ᴴ * (Aᴴ)ᵀ = (Aᴴ * A)ᵀ := by
  rw [transpose_mul, conjTranspose_transpose_eq_transpose_conjTranspose,
    conjTranspose_conjTranspose]

omit [DecidableEq N] in
theorem trace_cyclic_gram (D Y : Mat) :
    ((D*Y)ᴴ * (D*Y)).trace = ((Dᴴ * D) * (Y * Yᴴ)).trace := by
  rw [conjTranspose_mul]
  simp only [mul_assoc]
  simpa only [mul_assoc] using trace_mul_comm Yᴴ (Dᴴ * (D * Y))

/-- Real-part bound uniform under a unit-modulus rotation gives full complex
absolute value. Rotation is needed because the manuscript takes absolute
value after averaging the ordered product. -/
theorem complex_norm_le_of_phase (z : ℂ) (v : ℝ)
    (h : ∀ u : ℂ, ‖u‖ = 1 → |(u*z).re| ≤ v) : ‖z‖ ≤ v := by
  by_cases hz : z = 0
  · simpa [hz] using h 1 (by simp)
  let u : ℂ := star z / (‖z‖ : ℂ)
  have hnorm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact div_self (norm_ne_zero_iff.mpr hz)
  have hm : u * z = (‖z‖ : ℂ) := by
    dsimp [u]
    have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
    apply (div_mul_eq_mul_div (star z) (‖z‖ : ℂ) z).trans
    apply (div_eq_iff hn).mpr
    rw [← pow_two, mul_comm (star z) z]
    change z * (starRingEnd ℂ) z = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  simpa [hm, abs_of_nonneg (norm_nonneg z)] using h u hnorm

/-- Normalized real trace, as the previous CVYBase.normTrace interface.
This local presentation keeps the trace analysis independent of CVY
rounding imports. -/
noncomputable def normTrace : Mat →ₗ[ℝ] ℝ :=
  ((Fintype.card N : ℝ)⁻¹) • Complex.reLm.comp (Matrix.traceLinearMap N ℝ ℂ)

omit [DecidableEq N] in
theorem normTrace_apply (A : Mat) : normTrace A = A.trace.re / Fintype.card N := by
  change (Fintype.card N : ℝ)⁻¹ * A.trace.re = _
  rw [div_eq_inv_mul]

theorem normTrace_one [Nonempty N] : normTrace (1 : Mat) = 1 := by
  rw [normTrace_apply, trace_one, Complex.natCast_re]
  exact div_self (by positivity)

omit [DecidableEq N] in
private theorem rectSquare_entries (A : Mat) :
    (Aᴴ * A).trace.re = ∑ j, ∑ i, Complex.normSq (A i j) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.star_def, Complex.re_sum,
    ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

omit [DecidableEq N] in
/-- The weighted array argument from RevisedTensor.EnvelopeCost,
adapted to normalized trace by placing the inverse dimension in the
per-question weight. -/
theorem abs_weighted_trace_cauchy {T K : Type} [Fintype T] [Fintype K]
    (p : T → ℝ) (hp : ∀ t, 0 ≤ p t) (U V : T → K → Mat) :
    |∑ t, p t * ∑ a, ((U t a)ᴴ * V t a).trace.re| ≤
      √(∑ t, p t * ∑ a, ((U t a)ᴴ * U t a).trace.re) *
      √(∑ t, p t * ∑ a, ((V t a)ᴴ * V t a).trace.re) := by
  let emb (Y : T → K → Mat) : EuclideanSpace ℂ (T × (K × (N × N))) :=
    WithLp.toLp 2 fun j => (√(p j.1) : ℂ) * Y j.1 j.2.1 j.2.2.2 j.2.2.1
  have hnorm (Y : T → K → Mat) :
      ‖emb Y‖ ^ 2 = ∑ t, p t * ∑ a, ((Y t a)ᴴ * Y t a).trace.re := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [emb,Fintype.sum_prod_type, ← Complex.normSq_eq_norm_sq,Complex.normSq_mul,
      Complex.normSq_ofReal, Real.mul_self_sqrt (hp _),rectSquare_entries,Finset.mul_sum]
  have hpairs (t : T) (a : K) (j i : N) :
      star ((√(p t) : ℂ) * U t a i j) * ((√(p t) : ℂ) * V t a i j) =
        (p t : ℂ) * (star (U t a i j) * V t a i j) := by
    rw [star_mul, Complex.star_def, Complex.conj_ofReal]
    rw [show (p t : ℂ) = (√(p t) : ℂ) * (√(p t) : ℂ) by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hp t)]]
    ring
  have htr : (inner ℂ (emb U) (emb V)).re =
      ∑ t, p t * ∑ a, ((U t a)ᴴ * V t a).trace.re := by
    simp only [PiLp.inner_apply, RCLike.inner_apply', ← RCLike.star_def, emb,
      Fintype.sum_prod_type, hpairs,
      Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,Finset.mul_sum]
  rw [← htr, ← hnorm, ← hnorm, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) _ _)

omit [DecidableEq N] in
theorem abs_weighted_normTrace_cauchy {T K : Type} [Fintype T] [Fintype K]
    (p : T → ℝ) (hp : ∀ t, 0 ≤ p t) (U V : T → K → Mat) :
    |∑ t, p t * ∑ a, normTrace ((U t a)ᴴ * V t a)| ≤
      √(∑ t, p t * ∑ a, normTrace ((U t a)ᴴ * U t a)) *
      √(∑ t, p t * ∑ a, normTrace ((V t a)ᴴ * V t a)) := by
  have h := abs_weighted_trace_cauchy (fun t => p t / (Fintype.card N : ℝ))
    (fun t => div_nonneg (hp t) (by positivity)) U V
  simpa only [normTrace_apply,← Finset.sum_div,mul_div_assoc,div_mul_eq_mul_div] using h

end HaltingLCS.NativeRevisionConsequencesTraceCore

#print axioms HaltingLCS.NativeRevisionConsequencesTraceCore.complex_norm_le_of_phase
#print axioms HaltingLCS.NativeRevisionConsequencesTraceCore.contraction_gram
#print axioms HaltingLCS.NativeRevisionConsequencesTraceCore.Gram_transpose_eq
#print axioms HaltingLCS.NativeRevisionConsequencesTraceCore.trace_cyclic_gram

#print axioms HaltingLCS.NativeRevisionConsequencesTraceCore.abs_weighted_normTrace_cauchy
