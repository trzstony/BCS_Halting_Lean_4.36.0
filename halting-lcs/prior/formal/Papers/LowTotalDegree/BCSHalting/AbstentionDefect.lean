module

public import Papers.LowTotalDegree.BCSHalting.SharpSupport
public import Papers.LowTotalDegree.BCSHalting.EnsembleOptimization
public import Papers.LowTotalDegree.RevisedTensor.ResidualDefect
import Mathlib.Tactic

/-! The defect argument for the mass of the abstaining outcome (e5).
The overlap bound and the defect of the non-abstaining columns are inputs
from the decomposition estimates, not claimed results of this module. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting

open Matrix Finset RevisedTensor
open scoped ComplexOrder MatrixOrder

variable {N Q A S G : Type*} [Fintype N] [Fintype Q] [Fintype A]
  [Fintype S] [Fintype G] [Nonempty A]

open scoped Classical in
theorem abstention_defect_mass
    (law : CommonBlockLaw S Q) (f : S → Q → G → A) (B : S → G → Matrix N N ℂ)
    (hB : ∀ s, Comparison.IsPOVM (B s))
    (hcoll : ∀ s z g k, f s z g ≠ f s z k →
      (∑ x, if f s x g = f s x k then law.joint s z x else 0) ≤
        (∑ x, law.joint s z x) / 2)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    (havg : ∀ x a, (∑ s, (law.marginal s x : ℂ) •
        ∑ g ∈ univ.filter (fun g => f s x g = a), B s g) = (law.point x : ℂ) • M x a)
    {X Y Z : Matrix N N ℂ} (hZ : Z.PosSemidef) {s a : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a)
    (ha2 : a ^ 2 ≤ 64 * s)
    (hy : blockDefect law.point M Y ≤ 2 * s)
    (hclose : √(rectSquare (X - Y - Z)) ≤ 2 * √(2 : ℝ) * a)
    (hno : ∀ u : N → ℂ, (∃ v : N → ℂ, Z *ᵥ v = u) →
      realForm (1 : Matrix N N ℂ) u u = 1 →
      ∀ g : Q → A, (∑ x, law.point x * realForm (M x (g x)) u u) ≤ 7 / 8) :
    (Z * Z).trace.re ≤ (2 : ℝ) ^ 96 * (√(blockDefect law.point M X) + 25 * √s) ^ 2 := by
  let K (x : Q) (b : A) := CFC.sqrt (M x b)
  have hK (x : Q) (b : A) : (K x b).IsHermitian :=
    (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have hsq (x : Q) (b : A) : K x b * K x b = M x b :=
    CFC.sqrt_mul_sqrt_self _ ((hM x).1 b).nonneg
  have hnorm (V : Matrix N N ℂ) : blockDefect law.point M V ≤ rectSquare V :=
    blockDefect_le_mass law.point law.point_nonneg M K hK hsq V
  have hn := blockDefect_nonneg law.point law.point_total law.point_nonneg M K hK hsq
    (fun x => (hM x).2) Z
  have hneg (V : Matrix N N ℂ) : blockDefect law.point M (-V) = blockDefect law.point M V := by
    unfold blockDefect
    congr 1
    · simp [hsSquare]
    · simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg,
        Matrix.conjTranspose_neg]
  have htr (V W : Matrix N N ℂ) :
      √(blockDefect law.point M (V - W)) ≤
        √(blockDefect law.point M V) + √(blockDefect law.point M W) := by
    simpa only [sub_eq_add_neg, hneg] using
      blockDefect_triangle law.point law.point_nonneg law.point_total M hM V (-W)
  have h₁ := htr (X - Y) (X - Y - Z)
  have h₂ := htr X Y
  rw [sub_sub_cancel] at h₁
  have hay : a ≤ 8 * √s := by
    have h8 : (8 * √s) ^ 2 = 64 * s := by rw [mul_pow, Real.sq_sqrt hs]; norm_num
    exact (sq_le_sq₀ ha (by positivity)).mp (ha2.trans_eq h8.symm)
  have hy' := Real.sqrt_le_sqrt hy
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at hy'
  have hdelta := (Real.sqrt_le_sqrt (hnorm (X - Y - Z))).trans hclose
  have h25 : 17 * √(2 : ℝ) ≤ 25 := by
    have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  have ha' := mul_le_mul_of_nonneg_left hay (show 0 ≤ 2 * √(2 : ℝ) by positivity)
  have hbudget := mul_le_mul_of_nonneg_right h25 (Real.sqrt_nonneg s)
  have hb : √(blockDefect law.point M Z) ≤ √(blockDefect law.point M X) + 25 * √s := by
    nlinarith only [h₁, h₂, hdelta, hy', ha', hbudget]
  have hb2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hb 2
  rw [Real.sq_sqrt hn] at hb2
  have hm := sharp_defect_lower law f B hB hcoll M hM havg hZ hno
  exact (inv_mul_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ 96)).mp (hm.trans hb2)

open scoped Classical in
theorem optimal_abstention_defect_mass
    (law : CommonBlockLaw S Q) (f : S → Q → G → A) (B : S → G → Matrix N N ℂ)
    (hB : ∀ s, Comparison.IsPOVM (B s))
    (hcoll : ∀ s z g k, f s z g ≠ f s z k →
      (∑ x, if f s x g = f s x k then law.joint s z x else 0) ≤
        (∑ x, law.joint s z x) / 2)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    (havg : ∀ x a, (∑ s, (law.marginal s x : ℂ) •
        ∑ g ∈ univ.filter (fun g => f s x g = a), B s g) = (law.point x : ℂ) • M x a)
    {X Y Z : Matrix N N ℂ} (hZ : Z.PosSemidef) {s a : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a)
    (ha2 : a ^ 2 ≤ 64 * s)
    (hy : blockDefect law.point M Y ≤ 2 * s)
    (hclose : √(rectSquare (X - Y - Z)) ≤ 2 * √(2 : ℝ) * a)
    (W : Option (Q → A) → Matrix N N ℂ) (hW : Ensemble (X * X) W)
    (hmin : ∀ V, Ensemble (X * X) V →
      ensembleCost (abstainingCosts law.point M) W ≤
        ensembleCost (abstainingCosts law.point M) V)
    (hZn : Z * Z = W none) :
    (W none).trace.re ≤ (2 : ℝ) ^ 96 *
      (√(blockDefect law.point M X) + 25 * √s) ^ 2 := by
  rw [← hZn]
  exact abstention_defect_mass law f B hB hcoll M hM havg hZ hs ha ha2 hy hclose
    (optimal_abstention_no_prediction (X * X) law.point M W hW hmin Z hZ hZn)

end Papers.LowTotalDegree.BCSHalting
