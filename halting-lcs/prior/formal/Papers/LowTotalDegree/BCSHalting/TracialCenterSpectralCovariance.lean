module

public import Papers.LowTotalDegree.BCSHalting.CenterSpectralContraction
public import Papers.LowTotalDegree.BCSHalting.TracialCenterMeanCoefficients
import Mathlib.Tactic

/-! Lipschitz coefficient transforms commute with exact conjugation
on tracial-limit center elements. The proof estimates each actual
matrix commutator through the finite center overlap, not through
commutativity of the full ambient algebra. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialCenterSpectralCovariance

open Filter Topology Matrix CenterSignRounding CenterCoefficientBall CenterSpectralContraction
open TracialMatrixQuotient TracialBoundedClosure TracialQuotientAction TracialActionGeometry
open TracialUnitaryQuotient (GroupQuotient)
open scoped Matrix.Norms.Frobenius

variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (dim i)))

def ofCoefficients (f : ∀ i, J i → ℝ) (hf : ∀ i j, |f i j| ≤ 1) : BSeq dim :=
  ⟨fun i => form (Z i) (f i), ⟨1, by norm_num, fun i X => by
    simpa only [one_mul] using
      And.intro (form_left_contraction (Z i) (f i) (hf i) X)
        (form_right_contraction (Z i) (f i) (hf i) X)⟩⟩

theorem normalized_transform_le (U : TracialUnitaryQuotient.Seqs dim)
    (f h : ∀ i, J i → ℝ) (u : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hLip : ∀ x y, |u x - u y| ≤ L * |x - y|) (i : ℕ) :
    norm₂ dim i (conjugate (U i) (form (Z i) (u ∘ f i)) - form (Z i) (u ∘ h i)) ≤
      L * norm₂ dim i (conjugate (U i) (form (Z i) (f i)) - form (Z i) (h i)) := by
  unfold norm₂
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (conjugation_lipschitz (Z i) (U i) (f i) (h i) u L hL hLip)
    (Real.sqrt_nonneg _)

set_option maxHeartbeats 800000 in
-- Expose coordinates of the matrix quotient and its unitary group.
theorem transform_eq_of_conjugate
    (U : TracialUnitaryQuotient.Seqs dim) (f h : ∀ i, J i → ℝ)
    (hf : ∀ i j, |f i j| ≤ 1) (hh : ∀ i j, |h i j| ≤ 1)
    (u : ℝ → ℝ) (hu : ∀ x, |x| ≤ 1 → |u x| ≤ 1)
    (L : ℝ) (hL : 0 ≤ L) (hLip : ∀ x y, |u x - u y| ≤ L * |x - y|)
    (hEq : q dim (Ω : Filter ℕ)
        (unitaryMatrix dim U * ofCoefficients dim Z f hf * unitaryMatrix dim U⁻¹) =
      q dim (Ω : Filter ℕ) (ofCoefficients dim Z h hh)) :
    q dim (Ω : Filter ℕ)
        (unitaryMatrix dim U *
          ofCoefficients dim Z (fun i => u ∘ f i) (fun i j => hu _ (hf i j)) *
          unitaryMatrix dim U⁻¹) =
      q dim (Ω : Filter ℕ)
        (ofCoefficients dim Z (fun i => u ∘ h i) (fun i j => hu _ (hh i j))) := by
  have hLim := (q_eq_iff dim (Ω : Filter ℕ) _ _).mp hEq
  apply (q_eq_iff dim (Ω : Filter ℕ) _ _).mpr
  have hUpper := tendsto_const_nhds.mul hLim (a := L)
  simp only [mul_zero] at hUpper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper
    (fun i => norm₂_nonneg dim i _) ?_
  intro i
  have hUi : ((U⁻¹ i).val : M dim i) = star (U i).val := by
    change ((U i)⁻¹).val = _
    rw [← Unitary.star_eq_inv]
    rfl
  change norm₂ dim i (((U i).val * form (Z i) (u ∘ f i) * (U⁻¹ i).val) -
      form (Z i) (u ∘ h i)) ≤ L * norm₂ dim i
        (((U i).val * form (Z i) (f i) * (U⁻¹ i).val) - form (Z i) (h i))
  rw [hUi]
  exact normalized_transform_le dim Z U f h u L hL hLip i

variable {G : Type} [Group G] (φ : G →* GroupQuotient Ω dim)

theorem transform_covariant (g : G) (f h : ∀ i, J i → ℝ)
    (hf : ∀ i j, |f i j| ≤ 1) (hh : ∀ i j, |h i j| ≤ 1)
    (u : ℝ → ℝ) (hu : ∀ x, |x| ≤ 1 → |u x| ≤ 1)
    (L : ℝ) (hL : 0 ≤ L) (hLip : ∀ x y, |u x - u y| ≤ L * |x - y|)
    (hEq : exactAction dim (Ω : Filter ℕ) φ g (q dim Ω (ofCoefficients dim Z f hf)) =
      q dim Ω (ofCoefficients dim Z h hh)) :
    exactAction dim (Ω : Filter ℕ) φ g
        (q dim Ω (ofCoefficients dim Z (fun i => u ∘ f i) (fun i j => hu _ (hf i j)))) =
      q dim Ω (ofCoefficients dim Z (fun i => u ∘ h i) (fun i j => hu _ (hh i j))) := by
  obtain ⟨U, hU⟩ := QuotientGroup.mk_surjective (φ g)
  have hUq : TracialUnitaryQuotient.q (Ω : Filter ℕ) dim U = φ g := hU
  have hAct (X : BSeq dim) :
      exactAction dim (Ω : Filter ℕ) φ g (q dim Ω X) =
        q dim Ω (unitaryMatrix dim U * X * unitaryMatrix dim U⁻¹) := by
    calc
      _ = inner (embedUnits dim (Ω : Filter ℕ) (TracialUnitaryQuotient.q Ω dim U)) (q dim Ω X) := by
        rw [hUq]
        rfl
      _ = _ := exactAction_mk_apply dim (Ω : Filter ℕ) U X
  rw [hAct] at hEq ⊢
  exact transform_eq_of_conjugate dim Ω Z U f h hf hh u hu L hL hLip hEq

end Papers.LowTotalDegree.BCSHalting.TracialCenterSpectralCovariance
