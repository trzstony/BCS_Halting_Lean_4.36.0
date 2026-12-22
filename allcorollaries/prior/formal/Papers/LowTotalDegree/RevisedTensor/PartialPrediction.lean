module

public import Papers.LowTotalDegree.RevisedTensor.PartialEnsemble
import Mathlib.Tactic

/-! Realize the extracted ensemble as a question-independent partial table POVM. -/

@[expose] public section
namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset
open scoped ComplexOrder MatrixOrder

variable {Q A N S G : Type*} [Fintype Q] [Fintype A] [Fintype N]
  [Fintype S] [Fintype G] [Nonempty A]

omit [Nonempty A] in
open scoped Classical in
/-- The effects are in Bob's transposed Schmidt coordinates. None denotes abstention. -/
theorem realize_partial_ensemble
    (p : Q → ℝ) (M : Q → A → Matrix N N ℂ)
    {X : Matrix N N ℂ} (hX : X.PosDef)
    (F : (Q → A) → Matrix N N ℂ) (hF : ∀ g, (F g).PosSemidef)
    (hcap : (X * X - ∑ g, F g).PosSemidef) :
    ∃ P : Option (Q → A) → Matrix N N ℂ, Comparison.IsPOVM P ∧
      (∀ g, X * P (some g) * X = F g) ∧
      ∑ g, tableScore p M g (X * P (some g) * X) = ∑ g, tableScore p M g (F g) := by
  let Y := X⁻¹
  have hy : Y.IsHermitian := hX.posSemidef.inv.isHermitian
  have hdet := (Matrix.isUnit_iff_isUnit_det X).mp hX.isUnit
  have hxy : X * Y = 1 := Matrix.mul_nonsing_inv X hdet
  have hyx : Y * X = 1 := Matrix.nonsing_inv_mul X hdet
  let E (g : Q → A) := Y * F g * Y
  have hE (g : Q → A) : (E g).PosSemidef := by
    simpa only [E, hy.eq] using (hF g).conjTranspose_mul_mul_same Y
  have hEs : (1 - ∑ g, E g).PosSemidef := by
    have hh := hcap.conjTranspose_mul_mul_same Y
    have he : Y * (X * X) * Y = 1 := by rw [← Matrix.mul_assoc Y, hyx, Matrix.one_mul, hxy]
    simpa only [hy.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sum, Matrix.sum_mul, he, E]
      using hh
  let P (o : Option (Q → A)) := o.elim (1 - ∑ g, E g) E
  have hP : Comparison.IsPOVM P := by
    refine ⟨?_, ?_⟩
    · intro o
      cases o with
      | none => exact hEs
      | some g => exact hE g
    · rw [Fintype.sum_option]
      change (1 - ∑ g, E g) + ∑ g, E g = 1
      exact sub_add_cancel _ _
  have hr (g : Q → A) : X * P (some g) * X = F g := by
    change X * (Y * F g * Y) * X = F g
    rw [← Matrix.mul_assoc X (Y * F g) Y, ← Matrix.mul_assoc X Y,
      hxy, Matrix.one_mul, Matrix.mul_assoc (F g), hyx, Matrix.mul_one]
  exact ⟨P, hP, hr, sum_congr rfl fun g _ => congrArg (tableScore p M g) (hr g)⟩

open scoped Classical in
theorem partial_table_faithful
    (law : CommonBlockLaw S Q) (f : S → Q → G → A) (B : S → G → Matrix N N ℂ)
    (hB : ∀ s, Comparison.IsPOVM (B s))
    (hcoll : ∀ s z g k, f s z g ≠ f s z k →
      (∑ x, if f s x g = f s x k then law.joint s z x else 0) ≤
        (∑ x, law.joint s z x) / 2)
    (M N' : Q → A → Matrix N N ℂ)
    (hM : ∀ x, Comparison.IsPOVM (M x)) (hN : ∀ x, Comparison.IsPOVM (N' x))
    (havg : ∀ x a, (∑ s, (law.marginal s x : ℂ) •
        ∑ g ∈ univ.filter (fun g => f s x g = a), B s g) = (law.point x : ℂ) • M x a)
    {X : Matrix N N ℂ} (hX : X.PosDef) (ht : (X * X).trace.re = 1)
    (hδ : (∑ x, law.point x * Comparison.dsq X (M x) (N' x)) ≤ (1 / 100000 : ℝ) ^ 8 / 32) :
    ∃ P : Option (Q → A) → Matrix N N ℂ, Comparison.IsPOVM P ∧
      (1 / 100000 : ℝ) ^ 8 / 16 ≤ ∑ g, (X * P (some g) * X).trace.re ∧
      (3 / 4 : ℝ) * (∑ g, (X * P (some g) * X).trace.re) ≤
        ∑ g, tableScore law.point M g (X * P (some g) * X) := by
  have hdef := blockDefect_le_original_loss law.point law.point_nonneg law.point_total
    hX.posSemidef M N' hM hN
  have hdef' : blockDefect law.point M X ≤ (1 / 100000 : ℝ) ^ 8 / 16 := by linarith
  obtain ⟨F, hF, hc, hm, hg⟩ := extract_partial_ensemble law f B hB hcoll M hM havg
    hX.posSemidef ht hdef'
  obtain ⟨P, hP, hpF, hscore⟩ := realize_partial_ensemble law.point M hX F hF hc
  refine ⟨P, hP, ?_, ?_⟩
  · simpa only [Matrix.trace_sum, Complex.re_sum, hpF] using hm
  · rw [hscore]
    simp only [hpF, Finset.mul_sum]
    exact sum_le_sum fun g _ => hg g

end Papers.LowTotalDegree.RevisedTensor
