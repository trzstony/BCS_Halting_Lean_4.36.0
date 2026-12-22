module

public import Papers.LowTotalDegree.GridResidual
public import Papers.LowTotalDegree.BCSHalting.OptimalAbstention
import Mathlib.Tactic

/-! The residual of the actual abstaining table minimizer. Its defect bound
uses only the point POVM and the matrix rotation estimate. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset RevisedTensor BCSHalting
open scoped MatrixOrder ComplexOrder BigOperators

variable {Q A N : Type} [Fintype Q] [Fintype A] [Fintype N]

open scoped Classical in
theorem grid_optimal_residual_data [Nonempty A]
    (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (hp₁ : ∑ x, p x = 1)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    {X : Matrix N N ℂ} (hX : X.PosSemidef)
    (W : Option (Q → A) → Matrix N N ℂ) (hW : Ensemble (X * X) W)
    (hmin : ∀ V, Ensemble (X * X) V → ensembleCost (abstainingCosts p M) W ≤
      ensembleCost (abstainingCosts p M) V) :
    let s := ∑ f, (abstainingCosts p M (some f) * W (some f)).trace.re
    let Z := CFC.sqrt (W none)
    Z.PosSemidef ∧ Z * Z = W none ∧ (X * X - Z * Z).PosSemidef ∧
      √(blockDefect p M Z) ≤ √(blockDefect p M X) + 25 * √s ∧
      ∀ (u : N → ℂ) (f : Q → A), (∃ v : N → ℂ, Z *ᵥ v = u) →
        realForm (1 : Matrix N N ℂ) u u = 1 →
        (∑ x, p x * realForm (M x (f x)) u u) ≤ 7 / 8 := by
  let C := abstainingCosts p M
  let s := ∑ g : Q → A, (C (some g) * W (some g)).trace.re
  let Y := CFC.sqrt (∑ g : Q → A, W (some g))
  let Z := CFC.sqrt (W none)
  have hY : Y.PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have hZ : Z.PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have hY2 : Y * Y = ∑ g : Q → A, W (some g) := CFC.sqrt_mul_sqrt_self _
    (Matrix.posSemidef_sum _ fun g _ => hW.1 (some g)).nonneg
  have hZ2 : Z * Z = W none := CFC.sqrt_mul_sqrt_self _ (hW.1 none).nonneg
  have hstate : X * X = Y * Y + Z * Z := by
    rw [hY2, hZ2, add_comm, ← Fintype.sum_option]
    exact hW.2.symm
  have hcap : (X * X - Z * Z).PosSemidef := by
    rw [hstate, add_sub_cancel_right]
    simpa only [hY.isHermitian.eq] using Matrix.posSemidef_conjTranspose_mul_self Y
  have he (g : Q → A) := abstaining_table_is_effect p hp hp₁ M hM g
  have hs : 0 ≤ s := sum_nonneg fun g _ =>
    Comparison.re_trace_mul_nonneg (he g).1 (hW.1 (some g))
  obtain ⟨P, hP, _, hPZ, hZP, hnorm⟩ := optimal_abstention_overlap (X * X)
    p hp hp₁ M hM W hW hmin
  let a := √(hsSquare (P * Y))
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have ha2 : a ^ 2 ≤ 64 * s := by
    rw [Real.sq_sqrt (hsSquare_nonneg _)]
    exact hnorm
  have hclose := abstention_root_close hX hY hZ hP hPZ hZP hstate
  have hy := ensemble_cost_controls_defect p hp hp₁ M hM (fun g => W (some g)) (fun g => hW.1 _)
  have hno := optimal_abstention_no_prediction (X * X) p M W hW hmin Z hZ hZ2
  refine ⟨hZ, hZ2, hcap, ?_, fun u f hu hu1 => hno u hu hu1 f⟩
  let K (x : Q) (b : A) := CFC.sqrt (M x b)
  have hK (x : Q) (b : A) : (K x b).IsHermitian := (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have hsq (x : Q) (b : A) : K x b * K x b = M x b :=
    CFC.sqrt_mul_sqrt_self _ ((hM x).1 b).nonneg
  have hbound (V : Matrix N N ℂ) : blockDefect p M V ≤ rectSquare V :=
    blockDefect_le_mass p hp M K hK hsq V
  have hneg (V : Matrix N N ℂ) : blockDefect p M (-V) = blockDefect p M V := by
    unfold blockDefect
    congr 1
    · simp [hsSquare]
    · simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.conjTranspose_neg]
  have htr (V T : Matrix N N ℂ) :
      √(blockDefect p M (V - T)) ≤ √(blockDefect p M V) + √(blockDefect p M T) := by
    simpa only [sub_eq_add_neg, hneg] using blockDefect_triangle p hp hp₁ M hM V (-T)
  have h₁ := htr (X - Y) (X - Y - Z)
  have h₂ := htr X Y
  rw [sub_sub_cancel] at h₁
  have hay : a ≤ 8 * √s := by
    have h8 : (8 * √s) ^ 2 = 64 * s := by rw [mul_pow, Real.sq_sqrt hs]; norm_num
    exact (sq_le_sq₀ ha (by positivity)).mp (ha2.trans_eq h8.symm)
  have hy' := Real.sqrt_le_sqrt hy
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at hy'
  have hdelta := (Real.sqrt_le_sqrt (hbound (X - Y - Z))).trans hclose
  have h25 : 17 * √(2 : ℝ) ≤ 25 := by
    have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith only [h, Real.sqrt_nonneg (2 : ℝ)]
  have ha' := mul_le_mul_of_nonneg_left hay (show 0 ≤ 2 * √(2 : ℝ) by positivity)
  have hbudget := mul_le_mul_of_nonneg_right h25 (Real.sqrt_nonneg s)
  change √(blockDefect p M Z) ≤ √(blockDefect p M X) + 25 * √s
  nlinarith only [h₁, h₂, hdelta, hy', ha', hbudget]

open scoped Classical in
/-- Feed the M3 estimate on the actual support into the optimizer's
residual bound, keeping the exact factor 2^102 and the additive ε. -/
theorem grid_optimal_residual_mass [Nonempty A]
    (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (hp₁ : ∑ x, p x = 1)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    {X : Matrix N N ℂ} (hX : X.PosSemidef)
    (W : Option (Q → A) → Matrix N N ℂ) (hW : Ensemble (X * X) W)
    (hmin : ∀ V, Ensemble (X * X) V → ensembleCost (abstainingCosts p M) W ≤
      ensembleCost (abstainingCosts p M) V)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hM3 : ∀ {B : Type} [Fintype B] (J : Matrix N B ℂ), Jᴴ * J = 1 →
      ∀ (T : Matrix B B ℂ), T.PosDef → (X * X - J * (T * T) * Jᴴ).PosSemidef →
        GridResidualM3 p (fun q a => Jᴴ * M q a * J) T ε) :
    let s := ∑ f, (abstainingCosts p M (some f) * W (some f)).trace.re
    let Z := CFC.sqrt (W none)
    (W none).trace.re ≤ (2 : ℝ) ^ 102 * (blockDefect p M Z + ε) ∧
      √(blockDefect p M Z) ≤ √(blockDefect p M X) + 25 * √s := by
  let Z := CFC.sqrt (W none)
  have h := grid_optimal_residual_data p hp hp₁ M hM hX W hW hmin
  refine ⟨?_, h.2.2.2.1⟩
  have hZ : Z.PosSemidef := h.1
  have hz : Z * Z = W none := h.2.1
  change (W none).trace.re ≤ (2 : ℝ) ^ 102 * (blockDefect p M Z + ε)
  rw [← hz]
  by_cases hzero : Z = 0
  · rw [hzero]
    simpa [blockDefect, hsSquare] using (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ 102) hε)
  · obtain ⟨J, T, hJ, hT, hrep⟩ := positive_support_decomposition hZ
    have hcap : (X * X - J * (T * T) * Jᴴ).PosSemidef := by
      rw [← support_square J hJ T, ← hrep]
      exact h.2.2.1
    -- The subtype has a canonical decidable equality while the endpoint
    -- uses the classical one. Both give the same matrices.
    let d : DecidableEq {i // 0 < hZ.isHermitian.eigenvalues i} :=
      fun a b => Classical.propDecidable (a = b)
    have heq : d = Subtype.instDecidableEq := Subsingleton.elim _ _
    have hJ' : Jᴴ * J = (letI := d; (1 : Matrix _ _ ℂ)) := by
      rw [heq]
      exact hJ
    let Support : Type := {i // 0 < hZ.isHermitian.eigenvalues i}
    let _ : Fintype Support := inferInstance
    have hJ'' : Jᴴ * J = (1 : Matrix Support Support ℂ) := hJ'
    have hm : GridResidualM3 p (fun q a => Jᴴ * M q a * J) T ε :=
      @hM3 Support inferInstance J hJ'' T hT hcap
    exact grid_residual_mass_on_support p hp hp₁ M hM J hJ'' hT hrep hε hm h.2.2.2.2

end Papers.LowTotalDegree.Grid
