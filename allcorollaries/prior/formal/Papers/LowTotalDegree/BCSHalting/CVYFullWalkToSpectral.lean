module

public import Papers.LowTotalDegree.BCSHalting.CVYFullWordPairMoment
public import Papers.LowTotalDegree.BCSHalting.CVYFullWalkEffects
public import Papers.LowTotalDegree.BCSHalting.CVYFullLabelEnergy
import Mathlib.Tactic

/-! Normalized walk variance and the exact energy budget for the
common spectral cut; the bounded-degree rotator's gap remains explicit. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYFullWalkToSpectral

open Matrix Finset Cslib PolarCornerError CVYFullMatrixPoincare CVYFullMatrixWalkEnergy
open CVYFullWordPairMoment CVYFullWalkEffects CVYFullLabelEnergy CVYFullSpectralAmbientSlice
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder BigOperators

variable {n I K S R : Type} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype I] [Nonempty I]
variable [Fintype K] [Nonempty K] [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]
local notation "M" => Matrix n n ℂ
local notation "D" => (Fintype.card n : ℝ)

def hmass (G : RotationMap I K) (V : I → M) (j : ℕ) : ℝ := mass (iterate G V j) / D

def defect (G : RotationMap I K) (V : I → M) (j : ℕ) : ℝ := 1 - hmass G V j

omit [Nonempty K] in
theorem hmass_zero (G : RotationMap I K) (V : I → M) : hmass G V 0 = 1 := by
  have ho : ‖(1 : M)‖ ^ 2 = D := unitary_sq (1 : unitary M)
  simp only [hmass, iterate, mass, ho, Fintype.expect_const, div_self (by positivity : D ≠ 0)]

omit [Nonempty K] in
theorem defect_zero (G : RotationMap I K) (V : I → M) : defect G V 0 = 0 := by
  rw [defect, hmass_zero, sub_self]

omit [Nonempty n] in
theorem variance_eq_mass (X : I → M) : variance X = mass X - ‖mean X‖ ^ 2 := by
  let A := mean X
  have hh (i : I) : ‖X i - A‖ ^ 2 = ‖X i‖ ^ 2 + ‖A‖ ^ 2 - 2 * pair (X i) A := by
    rw [square_difference, pair_symm (X i) A]
    rfl
  change (𝔼 i, ‖X i - A‖ ^ 2) = mass X - ‖A‖ ^ 2
  simp only [hh, mass, expect_sub_distrib, expect_add_distrib, Fintype.expect_const, ← mul_expect]
  rw [← pair_mean_left, pair, ← norm_sq_gram]
  change mass X + ‖A‖ ^ 2 - 2 * ‖A‖ ^ 2 = mass X - ‖A‖ ^ 2
  ring

omit [Nonempty n] in
theorem normalized_variance (X : I → M) (ha : (mean X).IsHermitian) :
    variance X / D = mass X / D - tau (mean X * mean X) := by
  rw [variance_eq_mass, sub_div, tau, norm_sq_gram, ha.eq]

theorem W_nonneg (A : M) (hA : A.PosSemidef) (hc : A ≤ 1) :
    0 ≤ tau (A * A * (1 - A * A)) := by
  rw [tau, ← surplus_trace hA.isHermitian]
  exact div_nonneg (Finset.sum_nonneg fun i _ => CVYFullSpectralClipScalar.surplus_nonneg
    (hA.eigenvalues_nonneg i) (ALTSpectralRankTrace.eigenvalue_le_one _ _ hc i)) (by positivity)

set_option maxHeartbeats 850000 in
-- Convert the exact matrix-list walk bounds and occurrence weights to the physical trace scale.
theorem spectral_energy (G : RotationMap I K) (label : I → S ⊕ R)
    (U : S → unitary M) (V : R → unitary M) (μ : S → ℝ) (ν : R → ℝ)
    (hWeights : ∀ t, t.elim μ ν ≤ (4 / (Fintype.card I : ℝ)) * countWeight label t)
    (g : ℝ) (hg : 0 < g) (hGap : G.spectralExpansion ≤ 1 - g) (j : ℕ) :
    let W := fun i => labelOperator U V (label i)
    let X := iterate G W j
    let A := mean X
    let E := walkEnergy G W X / D
    let v := variance X / D
    A.PosSemidef ∧ A ≤ 1 ∧ 0 ≤ E ∧ E ≤ defect G W (j + 1) - defect G W j ∧
      v ≤ (4 / g) * E ∧ v = hmass G W j - tau (A * A) ∧
      (∑ s, μ s * normSq (A * (U s : M) - (U s : M) * A)) +
        (∑ r, ν r * normSq (((V r : M) - 1) * A)) ≤ (128 + 256 / g) * E := by
  dsimp only
  let W := fun i => labelOperator U V (label i)
  let X := iterate G W j
  let A := mean X
  let E := walkEnergy G W X / D
  let v := variance X / D
  have hL (i : I) := (labelOperator_contracts U V (label i)).1
  have hR (i : I) := (labelOperator_contracts U V (label i)).2
  have hA := mean_iterate_effect G W hL hR j
  have hCap : A ≤ 1 := Matrix.le_iff.mpr hA.2
  have hDrop := walk_energy_le_drop G W X hL hR
  have hD : 0 < D := by positivity
  have hEΔ : E ≤ defect G W (j + 1) - defect G W j := by
    have h := div_le_div_of_nonneg_right hDrop hD.le
    change _ ≤ (mass X - mass (step G W X)) / D at h
    rw [sub_div] at h
    unfold defect hmass
    change E ≤ (1 - mass (step G W X) / D) - (1 - mass X / D)
    linarith only [h]
  obtain ⟨hV, hLoc⟩ := walk_mean_energy G W X g hg hGap hL hR
  have hv₀ : 0 ≤ variance X := Finset.expect_nonneg fun _ _ => sq_nonneg _
  have hE₀ : 0 ≤ walkEnergy G W X := by
    have hp := (le_div_iff₀ hg).mp (hv₀.trans hV)
    linarith only [hp]
  have hVar : v ≤ (4 / g) * E := by
    have h := div_le_div_of_nonneg_right hV hD.le
    change variance X / D ≤ (4 / g) * (walkEnergy G W X / D)
    convert h using 1
    ring
  refine ⟨hA.1, hCap, div_nonneg hE₀ hD.le, hEΔ, hVar,
    normalized_variance X hA.1.isHermitian, ?_⟩
  have h := label_energy_bound label μ ν U V A hA.1.isHermitian hWeights
  have hBase : (16 * (8 * walkEnergy G W X + 4 * variance X)) ≥
      (∑ s, μ s * ‖A * (U s : M) - (U s : M) * A‖ ^ 2) +
        (∑ r, ν r * ‖((V r : M) - 1) * A‖ ^ 2) := by
    change meanLocalEnergy W (fun _ => A) ≤ _ at hLoc
    have h' := mul_le_mul_of_nonneg_left hLoc (show (0 : ℝ) ≤ 16 by norm_num)
    change _ ≤ 16 * (8 * walkEnergy G W X + 4 * variance X) at h'
    rw [meanLocalEnergy, Fintype.expect_eq_sum_div_card] at h'
    apply h.trans ?_
    have hEq : (16 / (Fintype.card I : ℝ)) * ∑ i, CVYFullLocalEnergy.localEnergy (W i) A =
        16 * ((∑ i, CVYFullLocalEnergy.localEnergy (W i) A) / (Fintype.card I : ℝ)) := by ring
    -- The outer label factor is sixteen, so leave the expression in that form.
    rw [hEq]
    exact h'
  have hf := div_le_div_of_nonneg_right hBase hD.le
  simp only [normSq, ← mul_div_assoc, ← Finset.sum_div, ← add_div]
  exact hf.trans (by
    simp only [mul_div_assoc, add_div]
    change 16 * (8 * E + 4 * v) ≤ _
    have he : 0 ≤ E := div_nonneg hE₀ hD.le
    calc
      _ ≤ 16 * (8 * E + 4 * ((4 / g) * E)) := by gcongr
      _ = _ := by ring)

end Papers.LowTotalDegree.BCSHalting.CVYFullWalkToSpectral
