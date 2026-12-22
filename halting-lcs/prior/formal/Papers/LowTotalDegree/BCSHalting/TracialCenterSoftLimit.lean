module

public import Papers.LowTotalDegree.BCSHalting.TracialCenterSoftEnergy
public import Papers.LowTotalDegree.BCSHalting.CenterSoftConvergence
import Mathlib.Tactic

/-! Construct the center-valued canonical sign by the one-sided
spectral cutoff, with sign zero equal to +1. Its complete metric limit
is an actual internal center sign, not a sign of an arbitrarily chosen
representative near zero. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialCenterSoftLimit

open Filter Topology UniformSpace Matrix CenterSignRounding CenterCoefficientBall
open TracialMatrixQuotient TracialLimitFunctional TracialCoordinateTrace TracialQuotientAction
open TracialHilbertAction TracialSignIndicators TracialDenseBounds TracialBoundedClosure
open TracialCenterInvariantL2 TracialCenterMeanCoefficients TracialCenterSignModule
open TracialCenterSpectralCovariance TracialCenterSoftEnergy TracialCenterSignRounding
open CenterSoftSign CenterSoftConvergence
open scoped BigOperators Matrix.Norms.Frobenius

variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (dim i)))

theorem coefficients_bound (f : ∀ i, J i → ℝ) (hf : ∀ i j, |f i j| ≤ 1) :
    BoundBy dim 1 (ofCoefficients dim Z f hf) := by
  intro i X
  change ‖form (Z i) (f i) * X‖ ≤ 1 * ‖X‖ ∧ ‖X * form (Z i) (f i)‖ ≤ 1 * ‖X‖
  exact ⟨by simpa only [one_mul] using form_left_contraction (Z i) (f i) (hf i) X,
    by simpa only [one_mul] using form_right_contraction (Z i) (f i) (hf i) X⟩

theorem soft_bound (f : ∀ i, J i → ℝ) (k : ℝ) : BoundBy dim 1 (softSeq dim Z f k) :=
  coefficients_bound dim Z _ _

theorem soft_box (f : ∀ i, J i → ℝ) (k : ℝ) : dense dim Ω (softSeq dim Z f k) ∈ box dim Ω Z :=
  ⟨softSeq dim Z f k, soft_bound dim Z f k, fun i => ⟨_, fun j => soft_abs k (f i j), rfl⟩, rfl⟩

theorem trace_lower (X : BSeq dim) (hX : BoundBy dim 1 X) :
    -1 ≤ mass dim Ω (q dim Ω X) := by
  apply ge_of_tendsto (mass_limit dim Ω X)
  apply Eventually.of_forall
  intro i
  have h := (norm₂_mul_bounds dim i _ _ (hX i 1)).1
  rw [mul_one, one_mul] at h
  have hN := (τ_norm_le dim i (X.val i)).trans (h.trans (norm₂_one_le dim i))
  have hR := (Complex.abs_re_le_norm (τ dim i (X.val i))).trans hN
  exact (abs_le.mp hR).1

theorem square_distance_le (X Y : BSeq dim) (hX : BoundBy dim 1 X) (hY : BoundBy dim 1 Y) :
    ‖dense dim Ω (X * X) - dense dim Ω (Y * Y)‖ ≤
      2 * ‖dense dim Ω X - dense dim Ω Y‖ := by
  apply le_of_tendsto_of_tendsto (dense_dist_limit dim Ω (X * X) (Y * Y))
    (tendsto_const_nhds.mul (dense_dist_limit dim Ω X Y))
  apply Eventually.of_forall
  intro i
  let x := X.val i
  let y := Y.val i
  change norm₂ dim i (x * x - y * y) ≤ 2 * norm₂ dim i (x - y)
  rw [show x * x - y * y = x * (x - y) + (x - y) * y by noncomm_ring]
  refine (norm₂_add dim i _ _).trans ?_
  have h1 := (norm₂_mul_bounds dim i x (x - y) (hX i (x - y))).1
  have h2 := (norm₂_mul_bounds dim i y (x - y) (hY i (x - y))).2
  linarith only [h1, h2]

set_option maxHeartbeats 1000000 in
-- The cutoff lives in the completed, dimension-dependent tracial algebra.
theorem exists_soft_sign (hΩ : (Ω : Filter ℕ) ≤ atTop) (f : ∀ i, J i → ℝ) :
    ∃ s : Signs dim Ω Z, Tendsto (fun n : ℕ => dense dim Ω (softSeq dim Z f n))
      atTop (𝓝 (signVector dim Ω Z s)) := by
  let X (n : ℕ) := softSeq dim Z f n
  let x (n : ℕ) := dense dim Ω (X n)
  let μ (n : ℕ) := mass dim Ω (q dim Ω (X n))
  have hμ : Antitone μ := by
    intro n m hnm
    have h := soft_energy dim Ω Z f (k := (n : ℝ)) (l := (m : ℝ)) (Nat.cast_nonneg n)
      (by exact_mod_cast hnm)
    change ‖x n - x m‖ ^ 2 ≤ 2 * (μ n - μ m) at h
    linarith only [h, sq_nonneg ‖x n - x m‖]
  have hμB : BddBelow (Set.range μ) := by
    refine ⟨-1, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact trace_lower dim Ω (X n) (soft_bound dim Z f n)
  have hX : CauchySeq x := by
    apply cauchy_of_monotone_trace_gap x μ hμ hμB
    intro n m hnm
    rw [dist_eq_norm]
    exact soft_energy dim Ω Z f (k := (n : ℝ)) (l := (m : ℝ)) (Nat.cast_nonneg n)
      (by exact_mod_cast hnm)
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hX
  have hzB : z ∈ box dim Ω Z :=
    (box_closed dim Ω Z hΩ).mem_of_tendsto hz
      (Eventually.of_forall (fun n => soft_box dim Ω Z f n))
  obtain ⟨Y, hY, hLocal, hEq⟩ := hzB
  choose b _ hb using hLocal
  have hSquare : q dim Ω Y * q dim Ω Y = 1 := by
    have hD := double_budget_tends_zero μ hμ hμB
    have hZ (n : ℕ) :
        ‖dense dim Ω (Y * Y) - dense dim Ω 1‖ ≤
          2 * ‖z - x n‖ + Real.sqrt (2 * (μ n - μ (2 * n))) := by
      have hSq := square_distance_le dim Ω Y (X n) hY (soft_bound dim Z f n)
      rw [hEq] at hSq
      have he := soft_defect dim Ω Z f (Nat.cast_nonneg n)
      have hDef : ‖dense dim Ω (X n * X n) - dense dim Ω 1‖ ≤
          Real.sqrt (2 * (μ n - μ (2 * n))) := by
        apply (Real.le_sqrt (norm_nonneg _)
          (mul_nonneg (by norm_num) (sub_nonneg.mpr (hμ (by omega))))).mpr
        simpa only [X, μ, Nat.cast_mul, Nat.cast_ofNat] using he
      exact (norm_sub_le_norm_sub_add_norm_sub _ (dense dim Ω (X n * X n)) _).trans
        (add_le_add hSq hDef)
    have hNorm : Tendsto (fun n => ‖z - x n‖) atTop (𝓝 0) := by
      simpa only [sub_self, norm_zero] using ((tendsto_const_nhds (x := z)).sub hz).norm
    have hRoot : Tendsto (fun n => Real.sqrt (2 * (μ n - μ (2 * n)))) atTop (𝓝 0) := by
      have hSqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hD
      rw [Real.sqrt_zero] at hSqrt
      apply hSqrt.congr
      intro n
      rw [Function.comp_apply]
    have hLim := (tendsto_const_nhds.mul hNorm (a := (2 : ℝ))).add hRoot
    simp only [mul_zero, add_zero] at hLim
    have hZero := ge_of_tendsto hLim (Eventually.of_forall hZ)
    have hYY : dense dim Ω (Y * Y) = dense dim Ω 1 :=
      sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hZero (norm_nonneg _)))
    rw [← (q dim Ω).map_mul, ← (q dim Ω).map_one]
    exact Completion.coe_injective (E dim Ω) hYY
  have hLift := lift_center_involution dim (Ω : Filter ℕ) Z Y b hb hSquare
  let bits : ∀ i, J i → ZMod 2 := fun i j => if 0 ≤ b i j then 0 else 1
  let s : Signs dim Ω Z :=
    ⟨signHom dim (Ω : Filter ℕ) Z (Multiplicative.ofAdd bits), ⟨Multiplicative.ofAdd bits, rfl⟩⟩
  have hs : signVector dim Ω Z s = z := by
    rw [← hEq]
    change coeL2 dim Ω ((embedUnits dim (Ω : Filter ℕ)
      (TracialUnitaryQuotient.q Ω dim (bitUnits dim Z bits))).val) = _
    rw [embedUnits_mk, show bitUnits dim Z bits = signUnits dim Z b from bitUnits_of_round dim Z b]
    exact congrArg (coeL2 dim Ω) hLift.symm
  refine ⟨s, ?_⟩
  rw [hs]
  exact hz

end Papers.LowTotalDegree.BCSHalting.TracialCenterSoftLimit
