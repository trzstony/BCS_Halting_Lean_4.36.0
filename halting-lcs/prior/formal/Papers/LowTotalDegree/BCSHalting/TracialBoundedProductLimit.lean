module

public import Papers.LowTotalDegree.BCSHalting.TracialPositiveSpectralLimit
import Mathlib.Tactic

/-! Multiplication is jointly continuous on uniformly multiplier-bounded
matrix sequences in the tracial L² metric. Only the bounded factors
actually present in the spectral-mask proof are used. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialBoundedProductLimit

open Filter Topology TracialMatrixQuotient TracialBoundedClosure
open TracialHilbertAction TracialDenseBounds TracialCenterWeakMask
open scoped Matrix.Norms.Frobenius

variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)

theorem dense_mul_left_contracts (F X Y : BSeq dim) (hF : BoundBy dim 1 F) :
    ‖dense dim Ω (F * X) - dense dim Ω (F * Y)‖ ≤ ‖dense dim Ω X - dense dim Ω Y‖ := by
  apply le_of_tendsto_of_tendsto (dense_dist_limit dim Ω _ _) (dense_dist_limit dim Ω _ _)
  apply Eventually.of_forall
  intro i
  change norm₂ dim i (F.val i * X.val i - F.val i * Y.val i) ≤ norm₂ dim i (X.val i - Y.val i)
  rw [← mul_sub]
  simpa only [one_mul] using (norm₂_mul_bounds dim i _ _ (hF i (X.val i - Y.val i))).1

theorem product_bound (X Y : BSeq dim) (hX : BoundBy dim 1 X) (hY : BoundBy dim 1 Y) :
    BoundBy dim 1 (X * Y) := by
  intro i F
  have hx (T : M dim i) := hX i T
  have hy (T : M dim i) := hY i T
  change ‖(X.val i * Y.val i) * F‖ ≤ 1 * ‖F‖ ∧ ‖F * (X.val i * Y.val i)‖ ≤ 1 * ‖F‖
  constructor
  · rw [mul_assoc]
    exact (by simpa only [one_mul] using (hx (Y.val i * F)).1 :
      ‖X.val i * (Y.val i * F)‖ ≤ ‖Y.val i * F‖).trans (hy F).1
  · rw [← mul_assoc]
    exact (by simpa only [one_mul] using (hy (F * X.val i)).2 :
      ‖(F * X.val i) * Y.val i‖ ≤ ‖F * X.val i‖).trans (hx F).2

theorem dense_mul_pair_tendsto (A B : ℕ → BSeq dim) (X Y : BSeq dim)
    (hA : ∀ n, BoundBy dim 1 (A n)) (hY : BoundBy dim 1 Y)
    (hTx : Tendsto (fun n => dense dim Ω (A n)) atTop (𝓝 (dense dim Ω X)))
    (hTy : Tendsto (fun n => dense dim Ω (B n)) atTop (𝓝 (dense dim Ω Y))) :
    Tendsto (fun n : ℕ => dense dim Ω (A n * B n)) atTop (𝓝 (dense dim Ω (X * Y))) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨n₁, hn₁⟩ := Metric.tendsto_atTop.mp hTx (ε / 2) (by positivity)
  obtain ⟨n₂, hn₂⟩ := Metric.tendsto_atTop.mp hTy (ε / 2) (by positivity)
  refine ⟨max n₁ n₂, fun n hn => ?_⟩
  have hx := hn₁ n ((le_max_left _ _).trans hn)
  have hy := hn₂ n ((le_max_right _ _).trans hn)
  rw [dist_eq_norm] at hx hy ⊢
  refine (norm_sub_le_norm_sub_add_norm_sub _ (dense dim Ω (A n * Y)) _).trans_lt ?_
  have h₁ := dense_mul_left_contracts dim Ω (A n) (B n) Y (hA n)
  have h₂ := dense_mul_right_contracts dim Ω (A n) X Y hY
  linarith only [hx, hy, h₁, h₂]

end Papers.LowTotalDegree.BCSHalting.TracialBoundedProductLimit
