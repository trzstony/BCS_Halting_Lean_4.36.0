module

public import Papers.LowTotalDegree.GridM3Minimax
public import Papers.LowTotalDegree.GridConstants
public import Papers.LowTotalDegree.RevisedTensor.SupportCompression
import Mathlib.Tactic

/-! Exact residual normalization and support transport for the grid
one-vector criterion. The operator estimate is imposed only on the true
square-state capped lists, before normalization. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset RevisedTensor
open scoped MatrixOrder ComplexOrder BigOperators

variable {N H I Q A : Type} [Fintype N] [Fintype H] [Fintype I] [Fintype Q] [Fintype A]

omit [Fintype I] in
/-- An isometric support inclusion preserves the defect of arbitrary (not
necessarily Hermitian) list matrices. -/
theorem grid_support_defect [DecidableEq H] (J : Matrix N H ℂ) (hJ : Jᴴ * J = 1)
    (T : Matrix H H ℂ) (p : Q → ℝ) (M : Q → A → Matrix N N ℂ) :
    blockDefect p M (J * T * Jᴴ) =
      blockDefect p (fun x a => Jᴴ * M x a * J) T := by
  have hstar : (J * T * Jᴴ)ᴴ = J * Tᴴ * Jᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  unfold blockDefect hsSquare
  rw [hstar]
  have hprod : J * Tᴴ * Jᴴ * (J * T * Jᴴ) = J * (Tᴴ * T) * Jᴴ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Jᴴ J, hJ, Matrix.one_mul]
  rw [hprod, support_trace J hJ]
  congr 1
  refine sum_congr rfl fun x _ => congrArg (p x * ·) ?_
  refine sum_congr rfl fun a _ => congrArg Complex.re ?_
  let V := Tᴴ * Jᴴ * M x a * J * T * Jᴴ * M x a
  calc
    _ = (J * V).trace := by simp only [V, Matrix.mul_assoc]
    _ = (V * J).trace := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [V, Matrix.mul_assoc]

omit [Fintype H] in
theorem checkedListDefect_real_smul
    (p : Q → ℝ) (M K : Q → A → Matrix N N ℂ) (r : ℝ) (W : I → Matrix N N ℂ) :
    checkedListDefect p M K (fun i => (r : ℂ) • W i) =
      r ^ 2 * checkedListDefect p M K W := by
  simp only [checkedListDefect, Matrix.mul_smul, Matrix.smul_mul, blockDefect_real_smul,
    ← mul_sum, mul_left_comm (p _) (r ^ 2)]

omit [Fintype H] [Fintype I] in
/-- Homogeneous form of the checked-list M3 estimate at an arbitrary
positive coefficient matrix (represented faithfully on its support). -/
def GridResidualM3 [DecidableEq N] (p : Q → ℝ) (M : Q → A → Matrix N N ℂ)
    (Z : Matrix N N ℂ) (ε : ℝ) : Prop :=
  ∀ {J : Type} [Fintype J] (W : J → Matrix N N ℂ),
    (Z * Z - ∑ j, W j * (W j)ᴴ).PosSemidef →
    (Z * Z - ∑ j, (W j)ᴴ * W j).PosSemidef →
    √(checkedListDefect p M (fun x a => CFC.sqrt (M x a)) W) ≤
      √((∑ j, blockDefect p M (W j)) / 2) + 28 * √ε + 14 * √(blockDefect p M Z)

omit [Fintype H] in
/-- Simultaneously rescale each admissible list entry and the coefficient
matrix; both marginal caps scale by exactly the same nonnegative weight. -/
theorem grid_scale_caps (r : ℝ) (Z : Matrix N N ℂ) (W : I → Matrix N N ℂ)
    (hl : (Z * Z - ∑ j, W j * (W j)ᴴ).PosSemidef)
    (hr : (Z * Z - ∑ j, (W j)ᴴ * W j).PosSemidef) :
    let V := (r : ℂ) • Z
    let U := fun j => (r : ℂ) • W j
    (V * V - ∑ j, U j * (U j)ᴴ).PosSemidef ∧
    (V * V - ∑ j, (U j)ᴴ * U j).PosSemidef := by
  simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Finset.smul_sum, ← smul_sub, ← pow_two]
  have hc : (0 : ℂ) ≤ (r : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow]
    exact Complex.nonneg_iff.mpr ⟨sq_nonneg r, Complex.ofReal_im (r ^ 2)⟩
  exact ⟨hl.smul hc, hr.smul hc⟩

open scoped Classical in
omit [Fintype H] [Fintype I] in
/-- Normalize the actual residual defect and list-wise operator error, then
invoke the exact M3 argument. No common-block sampler is assumed. -/
theorem grid_residual_mass_of_no_prediction [Nonempty A]
    (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    {Z : Matrix N N ℂ} (hZ : Z.PosDef) {ε : ℝ} (hε : 0 ≤ ε)
    (hM3 : GridResidualM3 p M Z ε)
    (hnp : ∀ (u : N → ℂ) (g : Q → A), realForm (1 : Matrix N N ℂ) u u = 1 →
      (∑ x, p x * realForm (M x (g x)) u u) ≤ 7 / 8) :
    (Z * Z).trace.re ≤ (2 : ℝ) ^ 102 * (blockDefect p M Z + ε) := by
  let h := (Z * Z).trace.re
  let d := blockDefect p M Z
  let K x a := CFC.sqrt (M x a)
  have hK (x : Q) (a : A) : (K x a).IsHermitian := (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have hsq (x : Q) (a : A) : K x a * K x a = M x a :=
    CFC.sqrt_mul_sqrt_self _ ((hM x).1 a).nonneg
  have hd : 0 ≤ d := blockDefect_nonneg p hp1 hp M K hK hsq (fun x => (hM x).2) Z
  by_contra! hneg
  have hp2 : 0 < (2 : ℝ) ^ 102 := by positivity
  have hh : 0 < h := lt_of_le_of_lt (by positivity) hneg
  have hsmall : d + ε ≤ ((2 : ℝ) ^ 102)⁻¹ * h := by
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ hp2).2 (by simpa only [mul_comm] using hneg.le)
  have hn := normalized_m3_budget hd hε hh hsmall
  let r := √h
  have hr : 0 < r := Real.sqrt_pos.2 hh
  have hr2 : r ^ 2 = h := Real.sq_sqrt hh.le
  let X := ((r⁻¹ : ℝ) : ℂ) • Z
  have hX : X.PosDef := by
    change ((r⁻¹ : ℝ) • Z).PosDef
    exact hZ.smul (inv_pos.mpr hr)
  have hrep : (r : ℂ) • X = Z := by
    rw [show X = ((r⁻¹ : ℝ) : ℂ) • Z from rfl, smul_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hr.ne', Complex.ofReal_one, one_smul]
  have htt : (X * X).trace.re = 1 := by
    simp only [X, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
      smul_eq_mul, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    rw [← pow_two, inv_pow, hr2]
    exact inv_mul_cancel₀ hh.ne'
  have hxδ : blockDefect p M X ≤ (1 / 4096 : ℝ) ^ 8 := by
    rw [show X = ((r⁻¹ : ℝ) : ℂ) • Z from rfl, blockDefect_real_smul, inv_pow, hr2,
      ← div_eq_inv_mul]
    exact hn.1.trans (by norm_num)
  have hxM3 : GridM3Budget p M X := by
    intro J _ W hl hrr
    let U := fun j => (r : ℂ) • W j
    have hc := grid_scale_caps r X W hl hrr
    dsimp only at hc
    rw [hrep] at hc
    have hm := hM3 U hc.1 hc.2
    have hdo : (∑ j, blockDefect p M (U j)) = h * ∑ j, blockDefect p M (W j) := by
      simp only [U, blockDefect_real_smul, hr2, ← mul_sum]
    rw [show U = (fun j => (r : ℂ) • W j) from rfl, checkedListDefect_real_smul, hr2,
      hdo, mul_div_assoc, Real.sqrt_mul hh.le, Real.sqrt_mul hh.le] at hm
    have hslack : 28 * √ε + 14 * √d ≤ r * (14 * (1 / 4096 : ℝ) ^ 4) := by
      have hm' := mul_le_mul_of_nonneg_left hn.2 hr.le
      have hhε : r * √(ε / h) = √ε := by
        rw [Real.sqrt_div hε, show √h = r from rfl, ← mul_div_assoc,
          mul_comm r, mul_div_cancel_right₀ _ hr.ne']
      have hhd : r * √(d / h) = √d := by
        rw [Real.sqrt_div hd, show √h = r from rfl, ← mul_div_assoc,
          mul_comm r, mul_div_cancel_right₀ _ hr.ne']
      rw [mul_add, mul_left_comm, hhε, mul_left_comm r 14, hhd] at hm'
      exact hm'.trans_eq (by congr 1; norm_num)
    apply (mul_le_mul_iff_right₀ hr).mp
    rw [mul_add]
    exact hm.trans (by linarith only [hslack])
  obtain ⟨u, g, hu, hg⟩ := grid_weighted_one_vector_faithful p hp hp1 M hM hX htt hxδ hxM3
  exact (not_lt_of_ge (hnp u g hu)) hg

open scoped Classical in
omit [Fintype I] in
/-- The faithfully compressed M3 premise suffices for the residual
bound on the original space and for a no-prediction premise restricted to
the range of the actual residual matrix. -/
theorem grid_residual_mass_on_support [Nonempty A]
    (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    (J : Matrix N H ℂ) (hJ : Jᴴ * J = 1)
    {T : Matrix H H ℂ} (hT : T.PosDef) {Z : Matrix N N ℂ} (hRep : Z = J * T * Jᴴ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hM3 : GridResidualM3 p (fun x a => Jᴴ * M x a * J) T ε)
    (hnp : ∀ (u : N → ℂ) (g : Q → A), (∃ v : N → ℂ, Z *ᵥ v = u) →
      realForm (1 : Matrix N N ℂ) u u = 1 →
      (∑ x, p x * realForm (M x (g x)) u u) ≤ 7 / 8) :
    (Z * Z).trace.re ≤ (2 : ℝ) ^ 102 * (blockDefect p M Z + ε) := by
  let B x a := Jᴴ * M x a * J
  have hB (x : Q) : Comparison.IsPOVM (B x) := by
    refine ⟨fun a => ((hM x).1 a).conjTranspose_mul_mul_same J, ?_⟩
    simp only [B, ← Matrix.sum_mul, ← Matrix.mul_sum, (hM x).2, Matrix.mul_one, hJ]
  have hnpT (u : H → ℂ) (g : Q → A) (hu : realForm (1 : Matrix H H ℂ) u u = 1) :
      (∑ x, p x * realForm (B x (g x)) u u) ≤ 7 / 8 := by
    have hdet := (Matrix.isUnit_iff_isUnit_det T).mp hT.isUnit
    have he : (J * T * Jᴴ) * J * T⁻¹ = J := by
      rw [Matrix.mul_assoc (J * T) Jᴴ J, hJ, Matrix.mul_one, Matrix.mul_assoc J,
        Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    have hrange : ∃ v : N → ℂ, Z *ᵥ v = J *ᵥ u := by
      refine ⟨J *ᵥ (T⁻¹ *ᵥ u), ?_⟩
      rw [hRep, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, he]
    have hunit : realForm (1 : Matrix N N ℂ) (J *ᵥ u) (J *ᵥ u) = 1 := by
      simpa only [support_realForm, Matrix.mul_one, hJ] using hu
    simpa only [support_realForm, B] using hnp (J *ᵥ u) g hrange hunit
  have h := grid_residual_mass_of_no_prediction p hp hp1 B hB hT hε hM3 hnpT
  rw [hRep, support_square J hJ, support_trace J hJ, grid_support_defect J hJ]
  exact h

end Papers.LowTotalDegree.Grid
