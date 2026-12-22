module

public import Papers.LowTotalDegree.BCSHalting.CenterRankExpectationLimit
public import Papers.LowTotalDegree.BCSHalting.ALTUniformSmoothing
import Mathlib.Tactic

/-! A single vanishing additive slack controls both ambient
commutant inequalities for the entire contraction ball. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterRankExpectationUniform
open Matrix Filter Set TracialMatrixQuotient TracialDenseBounds TracialHilbertAction
open CenterRankExpectation CenterRankExpectationLimit
open ALTContractionLift ALTTracialTransition ALTTracialEnergy ALTDiagonalPowers
open ALTNormalizedCoarea ALTEnergyVectors ALTSmoothingControl
open ALTSignedMatrixFamily EffectiveMatrixSOS
open scoped Matrix.Norms.Frobenius ComplexOrder Topology

variable {k : Type} [Fintype k] [Nonempty k]
variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)

theorem exists_uniform (U : k → Units dim) (E : ∀ i, M dim i →ₗ[ℂ] M dim i)
    (hE : ∀ i X, Contraction X → Contraction (E i X))
    (κ : ℝ) (hκ : 0 < κ)
    (P : L2 dim Ω →L[ℂ] L2 dim Ω)
    (hPE : ∀ X : ∀ i, Test dim i,
      dense dim Ω (boundedLift dim (fun i => ⟨E i (X i).1, hE i _ (X i).2⟩)) =
        P (dense dim Ω (boundedLift dim X)))
    (hGap : ∀ x, κ * ‖x - P x‖ ^ 2 ≤ completedEnergy dim Ω U x)
    (hFix : ∀ x, completedEnergy dim Ω U (P x) = 0) :
    ∃ β : ℕ → ℝ, Tendsto β Ω (𝓝 0) ∧ (∀ i, 0 ≤ β i) ∧
      (∀ i X, Contraction X →
        norm₂ dim i (X - E i X) ^ 2 ≤ normalizedEnergy (fun g => U g i) X / κ + β i) ∧
      ∀ i X, Contraction X → E i X = X → normalizedEnergy (fun g => U g i) X ≤ β i := by
  let F (i : ℕ) (X : Test dim i) : Test dim i := ⟨E i X.1, hE i _ X.2⟩
  let e (i : ℕ) (X : Test dim i) : ℝ :=
    max (norm₂ dim i (X.1 - (F i X).1) ^ 2 - normalizedEnergy (fun g => U g i) X.1 / κ)
      (normalizedEnergy (fun g => U g i) (F i X).1)
  have hN (i : ℕ) (X : Test dim i) :
      0 ≤ normalizedEnergy (fun g => U g i) X.1 := by rw [← energyVec_norm_sq]; positivity
  have h1 (i : ℕ) (X : Test dim i) :
      normalizedEnergy (fun g => U g i) X.1 ≤ 1 := by
    rw [← energyVec_norm_sq]
    apply pow_le_one₀ (norm_nonneg _)
    have hh := energyVec_le_norm (fun g => U g i) X.1
    rw [norm_normalizedVec, Fintype.card_fin] at hh
    exact hh.trans (test_norm_le dim i X)
  have hBound (i : ℕ) : BddAbove (range (e i)) := by
    refine ⟨4, ?_⟩
    rintro _ ⟨X, rfl⟩
    apply max_le
    · have hn := norm₂_add dim i X.1 (-(F i X).1)
      change norm₂ dim i (X.1 - (F i X).1) ≤ _ at hn
      have hn' : norm₂ dim i (-(F i X).1) = norm₂ dim i (F i X).1 := by simp [norm₂]
      have hh : norm₂ dim i (X.1 - (F i X).1) ≤ 2 := by
        rw [hn'] at hn
        linarith [test_norm_le dim i X, test_norm_le dim i (F i X)]
      have hs := pow_le_pow_left₀ (norm₂_nonneg dim i _) hh 2
      linarith [div_nonneg (hN i X) hκ.le]
    · exact (h1 i (F i X)).trans (by norm_num)
  have hSel (X : ∀ i, Test dim i) : Tendsto (fun i => e i (X i)) Ω (𝓝 0) := by
    let A := boundedLift dim X
    let B := boundedLift dim (fun i => F i (X i))
    let x := dense dim Ω A
    have hd : dense dim Ω B = P x := hPE X
    have hD := (dense_dist_limit dim Ω A B).pow 2
    have hA := (energy_norm_limit dim Ω U A).div_const κ
    have hB := energy_norm_limit dim Ω U B
    rw [hd, hFix] at hB
    rw [hd] at hD
    have hh : max (‖x - P x‖ ^ 2 - completedEnergy dim Ω U x / κ) 0 = 0 := by
      apply max_eq_right
      apply sub_nonpos.mpr
      rw [le_div_iff₀ hκ, mul_comm]
      exact hGap x
    have ht := (hD.sub hA).max hB
    change Tendsto (fun i => e i (X i)) Ω
      (𝓝 (max (‖x - P x‖ ^ 2 - completedEnergy dim Ω U x / κ) 0)) at ht
    rwa [hh] at ht
  let (i : ℕ) : Nonempty (Test dim i) := ⟨zeroTest dim i⟩
  obtain ⟨β, hb, hb₀, hβ⟩ := UniformSmoothingSlack.exists_uniform Ω (Test dim) e
    (fun i X => (hN i (F i X)).trans (le_max_right _ _)) hBound hSel
  refine ⟨β, hb, hb₀, ?_, ?_⟩
  · intro i X hX
    have h := (le_max_left _ _).trans (hβ i ⟨X, hX⟩)
    exact sub_le_iff_le_add'.mp h
  · intro i X hX hEq
    have h := (le_max_right _ _).trans (hβ i ⟨X, hX⟩)
    change normalizedEnergy (fun g => U g i) (E i X) ≤ β i at h
    rwa [hEq] at h

end Papers.LowTotalDegree.BCSHalting.CenterRankExpectationUniform
