module

public import Papers.LowTotalDegree.BCSHalting.SharpOneVector
public import Papers.LowTotalDegree.RevisedTensor.SupportCompression
import Mathlib.Tactic

/-! Extend the weighted prediction lemma to singular coefficient matrices. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting

open Matrix Finset RevisedTensor
open scoped ComplexOrder MatrixOrder

variable {Q A N S G : Type*} [Fintype Q] [Fintype A] [Fintype N]
  [Fintype S] [Fintype G] [Nonempty A]

open scoped Classical in
theorem sharp_one_vector
    (law : CommonBlockLaw S Q) (f : S → Q → G → A) (B : S → G → Matrix N N ℂ)
    (hB : ∀ s, Comparison.IsPOVM (B s))
    (hcoll : ∀ s z g k, f s z g ≠ f s z k →
      (∑ x, if f s x g = f s x k then law.joint s z x else 0) ≤
        (∑ x, law.joint s z x) / 2)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    (havg : ∀ x a, (∑ s, (law.marginal s x : ℂ) •
        ∑ g ∈ univ.filter (fun g => f s x g = a), B s g) = (law.point x : ℂ) • M x a)
    {X : Matrix N N ℂ} (hX : X.PosSemidef) (hX0 : X ≠ 0)
    (hδ : blockDefect law.point M X ≤ (1 / 4096 : ℝ) ^ 8 * (X * X).trace.re) :
    ∃ (u : N → ℂ) (g : Q → A), (∃ v : N → ℂ, X *ᵥ v = u) ∧
      realForm (1 : Matrix N N ℂ) u u = 1 ∧
      7 / 8 < ∑ x, law.point x * realForm (M x (g x)) u u := by
  obtain ⟨J, T, hJ, hT, hRep⟩ := positive_support_decomposition hX
  let H := {i // 0 < hX.isHermitian.eigenvalues i}
  let c (E : Matrix N N ℂ) : Matrix H H ℂ := Jᴴ * E * J
  let M' (x : Q) (a : A) := c (M x a)
  let B' (s : S) (g : G) := c (B s g)
  have hB' (s : S) : Comparison.IsPOVM (B' s) := support_compress_povm J hJ _ (hB s)
  have hM' (x : Q) : Comparison.IsPOVM (M' x) := support_compress_povm J hJ _ (hM x)
  have havg' (x : Q) (a : A) : (∑ s, (law.marginal s x : ℂ) •
      ∑ g ∈ univ.filter (fun g => f s x g = a), B' s g) = (law.point x : ℂ) • M' x a := by
    simpa only [c, M', B', Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      using congrArg c (havg x a)
  have ht : (X * X).trace.re = (T * T).trace.re :=
    congrArg Complex.re (calc
      (X * X).trace = ((J * T * Jᴴ) * (J * T * Jᴴ)).trace :=
        congrArg (fun Y : Matrix N N ℂ => (Y * Y).trace) hRep
      _ = (J * (T * T) * Jᴴ).trace := congrArg Matrix.trace (support_square J hJ T)
      _ = _ := support_trace J hJ _)
  have hδ' : blockDefect law.point M' T ≤ (1 / 4096 : ℝ) ^ 8 * (T * T).trace.re := by
    rw [← ht, ← support_defect J hJ T hT.isHermitian, ← hRep]
    exact hδ
  let t := (T * T).trace.re
  have ht0 : 0 < t := by
    have hXX : (X * X).PosSemidef := by
      simpa only [hX.isHermitian.eq] using Matrix.posSemidef_conjTranspose_mul_self X
    have hXX0 : X * X ≠ 0 := by
      intro h
      apply hX0
      exact Matrix.conjTranspose_mul_self_eq_zero.mp (by simpa only [hX.isHermitian.eq] using h)
    have hnz : (X * X).trace ≠ 0 := fun h => hXX0 (hXX.trace_eq_zero_iff.mp h)
    have hpos := Complex.pos_iff.mp (lt_of_le_of_ne hXX.trace_nonneg (Ne.symm hnz))
    change 0 < (T * T).trace.re
    rw [← ht]
    exact hpos.1
  let r := (√t)⁻¹
  have hr : 0 < r := inv_pos.mpr (Real.sqrt_pos.2 ht0)
  have hr2 : r ^ 2 * t = 1 := by
    rw [show r = (√t)⁻¹ from rfl, inv_pow, Real.sq_sqrt ht0.le, inv_mul_cancel₀ ht0.ne']
  let V : Matrix H H ℂ := (r : ℂ) • T
  have hV : V.PosDef := by
    change (r • T).PosDef
    exact hT.smul hr
  have hVt : (V * V).trace.re = 1 := by
    simp only [V, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
      smul_eq_mul, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    rw [← pow_two]
    exact hr2
  have hVδ : blockDefect law.point M' V ≤ (1 / 4096 : ℝ) ^ 8 := by
    rw [blockDefect_real_smul]
    exact (mul_le_mul_of_nonneg_left hδ' (sq_nonneg r)).trans (by
      change r ^ 2 * ((1 / 4096 : ℝ) ^ 8 * t) ≤ _
      rw [mul_left_comm, hr2, mul_one])
  let dc : DecidableEq H := fun a b => Classical.propDecidable (a = b)
  have hdc : dc = (fun a b => Subtype.instDecidableEq a b) := Subsingleton.elim _ _
  have hBc (s : S) : @Comparison.IsPOVM H dc G _ (B' s) := by rw [hdc]; exact hB' s
  have hMc (x : Q) : @Comparison.IsPOVM H dc A _ (M' x) := by rw [hdc]; exact hM' x
  obtain ⟨u, g, hu, hg⟩ := sharp_one_vector_faithful law f B' hBc hcoll M' hMc
    havg' hV hVt hVδ
  let _ : DecidableEq H := dc
  have hJc : Jᴴ * J = (1 : Matrix H H ℂ) := by
    change Jᴴ * J = (letI : DecidableEq H := dc; (1 : Matrix H H ℂ))
    rw [hdc]
    exact hJ
  refine ⟨J *ᵥ u, g, ?_, ?_, ?_⟩
  · let v := J *ᵥ (T⁻¹ *ᵥ u)
    have hdet := (Matrix.isUnit_iff_isUnit_det T).mp hT.isUnit
    have hEq : (J * T * Jᴴ) * J * T⁻¹ = J := by
      rw [Matrix.mul_assoc (J * T) Jᴴ J, hJc, Matrix.mul_one, Matrix.mul_assoc J,
        Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    refine ⟨v, ?_⟩
    calc
      X *ᵥ v = ((J * T * Jᴴ) * J * T⁻¹) *ᵥ u := by
        simpa only [v, Matrix.mulVec_mulVec, Matrix.mul_assoc] using
          congrArg (fun Y : Matrix N N ℂ => (Y * J * T⁻¹) *ᵥ u) hRep
      _ = _ := by rw [hEq]
  · rw [support_realForm, Matrix.mul_one, hJc]
    exact hu
  · simpa only [support_realForm, M', c] using hg

open scoped Classical in
/-- A support on which every normalized vector has at least one eighth
prediction error must carry defect proportional to its squared trace mass. -/
theorem sharp_defect_lower
    (law : CommonBlockLaw S Q) (f : S → Q → G → A) (B : S → G → Matrix N N ℂ)
    (hB : ∀ s, Comparison.IsPOVM (B s))
    (hcoll : ∀ s z g k, f s z g ≠ f s z k →
      (∑ x, if f s x g = f s x k then law.joint s z x else 0) ≤
        (∑ x, law.joint s z x) / 2)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    (havg : ∀ x a, (∑ s, (law.marginal s x : ℂ) •
        ∑ g ∈ univ.filter (fun g => f s x g = a), B s g) = (law.point x : ℂ) • M x a)
    {X : Matrix N N ℂ} (hX : X.PosSemidef)
    (hno : ∀ u : N → ℂ, (∃ v : N → ℂ, X *ᵥ v = u) →
      realForm (1 : Matrix N N ℂ) u u = 1 →
      ∀ g : Q → A, (∑ x, law.point x * realForm (M x (g x)) u u) ≤ 7 / 8) :
    ((2 : ℝ) ^ 96)⁻¹ * (X * X).trace.re ≤ blockDefect law.point M X := by
  rw [show ((2 : ℝ) ^ 96)⁻¹ = (1 / 4096 : ℝ) ^ 8 by norm_num]
  by_cases h0 : X = 0
  · subst X
    simp [blockDefect, hsSquare]
  · by_contra! hh
    obtain ⟨u, g, hu, hn, hg⟩ := sharp_one_vector law f B hB hcoll M hM havg hX h0 hh.le
    exact (not_lt_of_ge (hno u hu hn g)) hg

end Papers.LowTotalDegree.BCSHalting
