module

public import Papers.LowTotalDegree.RectangularRounding
import Mathlib.Tactic

/-! Rounding normalized finite mixtures while keeping both physical local dimensions. -/

@[expose] public section

namespace Papers.LowTotalDegree.MixedRounding

open Matrix Finset Comparison
open Papers.LowTotalDegree.Dilation
open Papers.LowTotalDegree.RectangularRounding
open scoped MatrixOrder ComplexOrder

variable {a b e L : Type} [Fintype a] [Fintype b] [Fintype e] [Fintype L]

/-- Loss of a normalized or unnormalized finite family of bipartite vectors. -/
noncomputable def lossSum (Z : e → Matrix a b ℂ) (P : L → Matrix a a ℂ)
    (Q : L → Matrix b b ℂ) : ℝ := ∑ i, loss (Z i) P Q

/-- Reduced state on the original left factor. -/
def leftDensity (Z : e → Matrix a b ℂ) : Matrix a a ℂ :=
  ∑ i, Z i * (Z i)ᴴ

/-- Reduced state on the original right factor, with Bob in transpose convention. -/
def rightDensity (Z : e → Matrix a b ℂ) : Matrix b b ℂ :=
  ∑ i, (Z i)ᴴ * Z i

omit [Fintype a] in
theorem left_pos (Z : e → Matrix a b ℂ) : (leftDensity Z).PosSemidef :=
  Matrix.posSemidef_sum _ fun i _ => Matrix.posSemidef_self_mul_conjTranspose (Z i)

omit [Fintype b] in
theorem right_pos (Z : e → Matrix a b ℂ) : (rightDensity Z).PosSemidef :=
  Matrix.posSemidef_sum _ fun i _ => Matrix.posSemidef_conjTranspose_mul_self (Z i)

lemma left_trace (Z : e → Matrix a b ℂ) : (leftDensity Z).trace = (rightDensity Z).trace := by
  simp only [leftDensity, rightDensity, trace_sum]
  exact sum_congr rfl fun i _ => trace_mul_comm _ _

private lemma defectAt_sum {t : Type} [Fintype t] (ρ : e → Matrix t t ℂ)
    (P : L → Matrix t t ℂ) :
    defectAt (∑ i, ρ i) P = ∑ i, defectAt (ρ i) P := by
  simp only [defectAt, trace_sum, Complex.re_sum, Matrix.sum_mul, Finset.sum_sub_distrib]
  congr 1
  exact sum_comm

private lemma sqrt_sum_three {f g u v : e → ℝ} (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hu : ∀ i, 0 ≤ u i)
    (h : ∀ i, √(f i) ≤ √(g i) + u i + v i) :
    √(∑ i, f i) ≤ √(∑ i, g i) + √(∑ i, u i ^ 2) + √(∑ i, v i ^ 2) := by
  let A (i : e) := √(g i) + u i
  have h1 := Merge.minkowski (fun _ : e => 1) (fun i => √(g i)) u A
    (fun _ => zero_le_one) (fun i => add_nonneg (Real.sqrt_nonneg _) (hu i))
    (fun _ => le_rfl)
  have h2 := Merge.minkowski (fun _ : e => 1) A v (fun i => √(f i))
    (fun _ => zero_le_one) (fun i => Real.sqrt_nonneg _) h
  simp only [one_mul, fun i => Real.sq_sqrt (hg i)] at h1
  simp only [one_mul, fun i => Real.sq_sqrt (hf i)] at h2
  have h1' := Real.sqrt_le_sqrt h1
  rw [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at h1'
  have h2' := Real.sqrt_le_sqrt h2
  rw [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at h2'
  exact h2'.trans (add_le_add h1' le_rfl)

variable [DecidableEq a] [DecidableEq b]

theorem lossSum_nonneg (Z : e → Matrix a b ℂ) {P : L → Matrix a a ℂ} {Q : L → Matrix b b ℂ}
    (hP : IsPOVM P) (hQ : IsPOVM Q) : 0 ≤ lossSum Z P Q :=
  sum_nonneg fun i _ => loss_nonneg (Z i) hP hQ

private lemma defect_budget (Z : e → Matrix a b ℂ) {P : L → Matrix a a ℂ}
    {Q : L → Matrix b b ℂ} (hP : IsPOVM P) (hQ : IsPOVM Q) :
    defectAt (leftDensity Z) P + defectAt (rightDensity Z) Q ≤ 2 * lossSum Z P Q := by
  simp only [leftDensity, rightDensity, defectAt_sum, ← Finset.sum_add_distrib,
    lossSum, Finset.mul_sum]
  exact sum_le_sum fun i _ => defect_sum hP hQ (Z i)

private lemma rounding_cost {u v w : Type} [Fintype u] [Fintype v] [Fintype w]
    (Z : e → Matrix v w ℂ) (V W : Matrix u v ℂ) :
    (∑ i, ‖hs ((W - V) * Z i)‖ ^ 2) =
      ((V - W) * leftDensity Z * (V - W)ᴴ).trace.re := by
  simp only [leftDensity, rounded_norm_sq V W, Matrix.mul_sum, Matrix.sum_mul,
    trace_sum, Complex.re_sum]

open Papers.LowTotalDegree.Filter (IsProjMeas)

/-- Original-space rounding simultaneously for all the pure components of a mixed state. -/
theorem round_original_mixed {P : L → Matrix a a ℂ} (hP : IsPOVM P)
    {Q : L → Matrix b b ℂ} (hQ : IsPOVM Q) (Z : e → Matrix a b ℂ)
    (hZ : (rightDensity Z).trace = 1) :
    ∃ (P' : L → Matrix a a ℂ) (Q' : L → Matrix b b ℂ), IsProjMeas P' ∧ IsProjMeas Q' ∧
      lossSum Z P' Q ≤ 9 * lossSum Z P Q ∧ lossSum Z P Q' ≤ 9 * lossSum Z P Q ∧
        lossSum Z P' Q' ≤ 16 * lossSum Z P Q := by
  classical
  let E := naimarkE (n := a) (G := L)
  let F := naimarkE (n := b) (G := L)
  let V := naimarkV P
  let U := naimarkV Q
  obtain ⟨hV, hE, hE1, hPV⟩ := naimark hP
  obtain ⟨hU, hF, hF1, hQU⟩ := naimark hQ
  have hp : BlockRounding.compress E V = P := funext hPV
  have hq : BlockRounding.compress F U = Q := funext hQU
  let DP := defectAt (leftDensity Z) P
  let DQ := defectAt (rightDensity Z) Q
  have hZ' : (leftDensity Z).trace = 1 := (left_trace Z).trans hZ
  obtain ⟨W, hW, hWP, hW1, hw⟩ := Round.round_isometry hV hE hE1 (left_pos Z) hZ'
  obtain ⟨T, hT, hTQ, hT1, ht⟩ := Round.round_isometry hU hF hF1 (right_pos Z) hZ
  let P' := BlockRounding.compress E W
  let Q' := BlockRounding.compress F T
  have hP' : IsProjMeas P' := ⟨hWP, hW1⟩
  have hQ' : IsProjMeas Q' := ⟨hTQ, hT1⟩
  let p : e → ℝ := fun i => ‖hs ((W - V) * Z i)‖
  let q : e → ℝ := fun i => ‖hs ((T - U) * (Z i)ᴴ)‖
  have hpCost : ∑ i, p i ^ 2 ≤ 2 * DP := by
    change (∑ i, ‖hs ((W - V) * Z i)‖ ^ 2) ≤ _
    rw [rounding_cost Z V W]
    dsimp only [DP]
    rw [defectAt, hZ', Complex.one_re]
    simpa only [← hPV] using hw
  have hqCost : ∑ i, q i ^ 2 ≤ 2 * DQ := by
    change (∑ i, ‖hs ((T - U) * (Z i)ᴴ)‖ ^ 2) ≤ _
    rw [rounding_cost (fun i => (Z i)ᴴ) U T]
    have hρ : leftDensity (fun i => (Z i)ᴴ) = rightDensity Z := by
      simp [leftDensity, rightDensity]
    rw [hρ]
    dsimp only [DQ]
    rw [defectAt, hZ, Complex.one_re]
    simpa only [← hQU] using ht
  have hP0 : 0 ≤ DP := by linarith [sum_nonneg (fun i (_ : i ∈ univ) => sq_nonneg (p i))]
  have hQ0 : 0 ≤ DQ := by linarith [sum_nonneg (fun i (_ : i ∈ univ) => sq_nonneg (q i))]
  have hcost := Tensor.rounding_costs (lossSum_nonneg Z hP hQ) hP0 hQ0 (defect_budget Z hP hQ)
  have hp' := ResidualBoost.projMeas_isPOVM hP'
  have hq' := ResidualBoost.projMeas_isPOVM hQ'
  have hleft (i : e) : √(loss (Z i) P' Q) ≤ √(loss (Z i) P Q) + p i + (fun _ : e => 0) i := by
    have h := perturb hE hF hE1 hF1 hV hW hU hU (Z i)
    change √(loss (Z i) P' (BlockRounding.compress F U)) ≤
      √(loss (Z i) (BlockRounding.compress E V) (BlockRounding.compress F U)) +
        p i + ‖hs ((U - U) * (Z i)ᴴ)‖ at h
    simpa only [hq, hp, sub_self, Matrix.zero_mul, show
      hs (0 : Matrix (b × L) a ℂ) = 0 from rfl, norm_zero] using h
  have hright (i : e) : √(loss (Z i) P Q') ≤ √(loss (Z i) P Q) + (fun _ : e => 0) i + q i := by
    have h := perturb hE hF hE1 hF1 hV hV hU hT (Z i)
    change √(loss (Z i) (BlockRounding.compress E V) Q') ≤
      √(loss (Z i) (BlockRounding.compress E V) (BlockRounding.compress F U)) +
        ‖hs ((V - V) * Z i)‖ + q i at h
    simpa only [hq, hp, sub_self, Matrix.zero_mul, show
      hs (0 : Matrix (a × L) b ℂ) = 0 from rfl, norm_zero] using h
  have hboth (i : e) : √(loss (Z i) P' Q') ≤ √(loss (Z i) P Q) + p i + q i := by
    have h := perturb hE hF hE1 hF1 hV hW hU hT (Z i)
    change √(loss (Z i) P' Q') ≤
      √(loss (Z i) (BlockRounding.compress E V) (BlockRounding.compress F U)) + p i + q i at h
    simpa only [hp, hq] using h
  have h1 := sqrt_sum_three (fun i => loss_nonneg (Z i) hp' hQ)
    (fun i => loss_nonneg (Z i) hP hQ) (fun i => norm_nonneg (hs ((W - V) * Z i))) hleft
  have h2 := sqrt_sum_three (fun i => loss_nonneg (Z i) hP hq')
    (fun i => loss_nonneg (Z i) hP hQ) (fun _ => le_rfl) hright
  have h3 := sqrt_sum_three (fun i => loss_nonneg (Z i) hp' hq')
    (fun i => loss_nonneg (Z i) hP hQ) (fun i => norm_nonneg (hs ((W - V) * Z i))) hboth
  simp only [zero_pow (by decide : 2 ≠ 0), sum_const_zero, Real.sqrt_zero, add_zero] at h1 h2
  have square {s t : ℝ} (hs : 0 ≤ s) (h : √s ≤ t) : s ≤ t ^ 2 := by
    have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rwa [Real.sq_sqrt hs] at hh
  exact ⟨P', Q', hP', hQ',
    (square (lossSum_nonneg Z hp' hQ) (h1.trans (by
      exact add_le_add le_rfl (Real.sqrt_le_sqrt hpCost)))).trans hcost.1,
    (square (lossSum_nonneg Z hP hq') (h2.trans (by
      exact add_le_add le_rfl (Real.sqrt_le_sqrt hqCost)))).trans hcost.2.1,
    (square (lossSum_nonneg Z hp' hq') (h3.trans (by
      exact add_le_add (add_le_add le_rfl (Real.sqrt_le_sqrt hpCost)) (Real.sqrt_le_sqrt hqCost)
      ))).trans hcost.2.2⟩

end Papers.LowTotalDegree.MixedRounding
