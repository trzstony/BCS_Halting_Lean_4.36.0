module
public import Papers.LowTotalDegree.BCSHalting.CenterWalkEnergy
public import Papers.LowTotalDegree.BCSHalting.CenterBlockVariance
public import Papers.LowTotalDegree.BCSHalting.CenterPolarWalkComparison
import Mathlib.Tactic

/-! A bounded center vector supported on one block has small held-walk
energy if it approximately commutes with the polar corner unitaries.
All error terms use the actual block trace rather than the ambient rank. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterPolarFixed
open Matrix Finset CenterSignRounding CenterMarkovBoundary CenterMarkovNormalized
open CornerLocalConjugation CornerWordTransport PolarCornerBothSides
open CenterWalkEnergy CenterBlockVariance WeightedAlmostErgodic WeightedCoareaEnergy
open HeldRestrictedKernel CenterPolarWalkComparison
open scoped BigOperators Matrix.Norms.Frobenius
variable {J n S : Type} [Fintype J] [DecidableEq J] [Fintype n] [DecidableEq n] [Fintype S]
local notation "M" => Matrix n n ℂ
variable (A : Atoms J n)

theorem form_supported (B : J → Bool) (f : J → ℝ) (hf : ∀ i, B i = false → f i = 0) :
    cutProj A B * form A f = form A f ∧ form A f * cutProj A B = form A f := by
  constructor <;> unfold cutProj <;> rw [form_mul] <;>
    apply congrArg (form A) <;> funext i <;>
      cases hi : B i <;> simp [WeightedCutHilbert.indicator, hi, hf]

set_option maxHeartbeats 700000 in
-- Matrix commutator norms contain reducible Frobenius subtype operations.
theorem comm_polar_bound (B : J → Bool) (f : J → ℝ)
    (hf : ∀ i, |f i| ≤ 1) (hB : ∀ i, B i = false → f i = 0)
    (U : unitary M) (V : CornerUnitary (cutProj A B)) :
    ‖comm (U : M) (form A f)‖ ≤
      ‖comm V.val (form A f)‖ + 2 * ‖(U : M) * cutProj A B - V.val‖ := by
  let Q := cutProj A B
  let X := form A f
  have hQ := cutProj_hermitian A B
  obtain ⟨h₁, h₂⟩ := form_supported A B f hB
  obtain ⟨hl, hr⟩ := form_contraction A f hf
  let R := comm (U : M) X
  let T := comm V.val X
  let a : ℝ := ‖(U : M) * Q - V.val‖
  let b : ℝ := ‖Q * (U : M) - V.val‖
  have h : ‖R - T‖ ≤ a + b := commutator_change Q X (U : M) V.val h₁ h₂ hl hr
  have he : b = a := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (left_right_polar_errors_eq U Q V.val hQ V.left V.right)
  have ht : ‖R‖ ≤ ‖R - T‖ + ‖T‖ :=
    (congrArg norm (sub_add_cancel R T)).symm.le.trans (norm_add_le (R - T) T)
  change ‖R‖ ≤ ‖T‖ + 2 * a
  linarith only [ht, h, he]

theorem cutMass_normalized (B : J → Bool) :
    cutMass (μ A) B = (cutProj A B).trace.re / (Fintype.card n : ℝ) := by
  rw [trace_cut, cutMass, cutMass, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : B i = true <;> simp [hi, μ]

theorem held_energy_of_comm_bound [Nonempty n] [Nonempty S] (B : J → Bool) (f : J → ℝ)
    (U : S → unitary M) (hB : 0 < (cutProj A B).trace.re) {ε : ℝ}
    (h : ∀ u, ‖comm (U u : M) (form A f)‖ /
      Real.sqrt (cutProj A B).trace.re ≤ ε) :
    energy (heldWeight (μ A) (w A U) B) f ≤ ε ^ 2 / 4 := by
  have hd : 0 < (Fintype.card n : ℝ) := by positivity
  have hm : 0 < cutMass (μ A) B := by
    rw [cutMass_normalized]; exact div_pos hB hd
  have hbound := held_energy_le (μ A) (w A U) B f (w_nonneg A U) hm
  rw [energy_lazy, cutMass_normalized] at hbound
  apply hbound.trans
  have hpt (u : S) : ‖comm (U u : M) (form A f)‖ ^ 2 ≤ ε ^ 2 * (cutProj A B).trace.re := by
    have hu := (div_le_iff₀ (Real.sqrt_pos.2 hB)).1 (h u)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hu 2
    rwa [mul_pow, Real.sq_sqrt hB.le] at hsq
  have hav := Finset.expect_le_expect fun u (_ : u ∈ Finset.univ) => hpt u
  simp only [Fintype.expect_const] at hav
  change (𝔼 u, ‖comm (U u : M) (form A f)‖ ^ 2) /
    (4 * Fintype.card n : ℝ) / ((cutProj A B).trace.re / (Fintype.card n : ℝ)) ≤ _
  let x : ℝ := 𝔼 u, ‖comm (U u : M) (form A f)‖ ^ 2
  let m : ℝ := (cutProj A B).trace.re
  let d : ℝ := Fintype.card n
  change x / (4 * d) / (m / d) ≤ ε ^ 2 / 4
  have he : x / (4 * d) / (m / d) = x / (4 * m) := by
    field_simp [show d ≠ 0 from hd.ne', show m ≠ 0 from hB.ne']
  rw [he]
  change x ≤ ε ^ 2 * m at hav
  exact (div_le_div_of_nonneg_right hav (by positivity : 0 ≤ 4 * (cutProj A B).trace.re)).trans_eq
    (by field_simp [show m ≠ 0 from hB.ne']; rfl)

end Papers.LowTotalDegree.BCSHalting.CenterPolarFixed
