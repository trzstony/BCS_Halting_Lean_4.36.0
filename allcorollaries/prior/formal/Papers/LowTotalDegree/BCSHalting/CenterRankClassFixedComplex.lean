module

public import Papers.LowTotalDegree.BCSHalting.CenterRankClassComplex
public import Papers.LowTotalDegree.BCSHalting.TracialActionGeometry
import Mathlib.Tactic

/-! A common, nonzero scalar puts a bounded real diagonal matrix sequence
in the coordinate coefficient box. Thus checking arbitrary box points
under the exact conjugation action suffices for its whole complex center. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterRankClassFixedComplex

open Matrix Filter Finset TracialMatrixQuotient TracialQuotientAction TracialActionGeometry
open TracialHilbertCore TracialCenterMeanCoefficients TracialCenterSpectralCovariance
open CenterSignRounding CenterCoefficientBall CenterRankClassInternal CenterRankClassComplex
open LocalCenterNormalizer
open scoped BigOperators Matrix.Norms.Frobenius

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

theorem form_mul_atom (Z : Atoms I K) (f : I → ℝ) (j : I) :
    form Z f * Z.p j = (f j : ℂ) • Z.p j := by
  simp only [form, Matrix.sum_mul, smul_mul_assoc, Z.mul, smul_ite, smul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (d : ℕ → ℕ) (Ω : Ultrafilter ℕ)
local notation "R" => RingQuotient d (Ω : Filter ℕ)
local notation "π" => q d (Ω : Filter ℕ)

theorem box_scale (Z : ∀ i, Atoms (J i) (Fin (d i))) (Y : BSeq d)
    (f : ∀ i, J i → ℝ) (hf : ∀ i, Y.val i = form (Z i) (f i)) :
    ∃ (K : ℝ) (V : BSeq d), 0 < K ∧
      (∀ i, coefficientBox d Z i (V.val i)) ∧ Y = (K : ℂ) • V := by
  classical
  obtain ⟨b, hb, hY⟩ := Y.property
  let g (i : ℕ) (j : J i) := if (Z i).p j = 0 then 0 else f i j / (b + 1)
  have hg (i : ℕ) (j : J i) : |g i j| ≤ 1 := by
    by_cases h : (Z i).p j = 0
    · simp [g, h]
    · have hh := (hY i ((Z i).p j)).1
      rw [hf i, form_mul_atom, norm_smul, Complex.norm_real] at hh
      have hnorm : 0 < ‖(Z i).p j‖ := norm_pos_iff.mpr h
      have hCoeff : |f i j| ≤ b := le_of_mul_le_mul_right hh hnorm
      dsimp only [g]
      rw [ite_eq_right h, abs_div, abs_of_nonneg (by positivity : 0 ≤ b + 1),
        div_le_iff₀ (by positivity : 0 < b + 1), one_mul]
      linarith
  let V : BSeq d := ofCoefficients d Z g hg
  refine ⟨b + 1, V, by positivity, fun i => ⟨g i, hg i, rfl⟩, ?_⟩
  apply Subtype.ext
  funext i
  change Y.val i = ((b + 1 : ℝ) : ℂ) • form (Z i) (g i)
  rw [hf i, ← form_smul]
  unfold form
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : (Z i).p j = 0
  · simp [h]
  · have hz : b + 1 ≠ 0 := by positivity
    dsimp only [g]
    rw [ite_eq_right h, mul_div_cancel₀ _ hz]

variable {G : Type} [Group G]
variable (φ : G →* TracialUnitaryQuotient.GroupQuotient (Ω : Filter ℕ) d)
local notation "α" => exactAction d (Ω : Filter ℕ) φ

theorem action_smul (g : G) (c : ℂ) (x : R) :
    α g (c • x) = c • α g x := by
  rw [exactAction_apply, exactAction_apply, mul_smul_comm, smul_mul_assoc]

theorem re_fixed (g : G) {x : R} (h : α g x = x) :
    α g (rePart d Ω x) = rePart d Ω x := by
  rw [rePart, action_smul, (α g).map_add, exactAction_star, h]

theorem im_fixed (g : G) {x : R} (h : α g x = x) :
    α g (imPart d Ω x) = imPart d Ω x := by
  rw [imPart, action_smul, (α g).map_add, action_smul, exactAction_star, h]

variable (n r : ∀ i, J i → ℕ) [∀ i j, NeZero (n i j)]
variable (T : ∀ i : ℕ, Matrix (Σ j : J i, Fin (n i j) × Fin (r i j))
  (Σ j : J i, Fin (n i j) × Fin (r i j)) ℂ ≃⋆ₐ[ℂ] Matrix (Fin (d i)) (Fin (d i)) ℂ)
theorem fixed_parts_of_center (C : Subring (RingQuotient d (Ω : Filter ℕ)))
    (hC : HasInternalRankModel d n r T (Ω : Filter ℕ) C)
    (P : Subgroup G) {x : R} (hx : x ∈ centerIn C)
    (hFix : ∀ g ∈ P, α g x = x) :
    ∃ (U V : BSeq d) (k l : ℝ), 0 < k ∧ 0 < l ∧
      (∀ i, coefficientBox d (A d n r T) i (U.val i)) ∧
      (∀ i, coefficientBox d (A d n r T) i (V.val i)) ∧
      (∀ g ∈ P, α g (π U) = π U) ∧ (∀ g ∈ P, α g (π V) = π V) ∧
      x = (k : ℂ) • π U + Complex.I • ((l : ℂ) • π V) := by
  obtain ⟨X, Y, f, b, hX, hY, hf, hb⟩ := real_imag_reps d n r T Ω C hC hx
  obtain ⟨k, U, hk, hU, hXU⟩ := box_scale d (A d n r T) X f hf
  obtain ⟨l, V, hl, hV, hYV⟩ := box_scale d (A d n r T) Y b hb
  have hu : (k : ℂ) • π U = rePart d Ω x := by
    change π ((k : ℂ) • U) = _
    rwa [← hXU]
  have hv : (l : ℂ) • π V = imPart d Ω x := by
    change π ((l : ℂ) • V) = _
    rwa [← hYV]
  have hkn : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hln : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  refine ⟨U, V, k, l, hk, hl, hU, hV, ?_, ?_, ?_⟩
  · intro g hg
    have hh := re_fixed d Ω φ g (hFix g hg)
    rw [← hu, action_smul] at hh
    exact (smul_right_injective (M := RingQuotient d (Ω : Filter ℕ)) hkn) hh
  · intro g hg
    have hh := im_fixed d Ω φ g (hFix g hg)
    rw [← hv, action_smul] at hh
    exact (smul_right_injective (M := RingQuotient d (Ω : Filter ℕ)) hln) hh
  · rw [hu, hv, re_add_im]

theorem fixed_transfer (C : Subring (RingQuotient d (Ω : Filter ℕ)))
    (hC : HasInternalRankModel d n r T (Ω : Filter ℕ) C) (P Q : Subgroup G)
    (hBox : ∀ U : BSeq d, (∀ i, coefficientBox d (A d n r T) i (U.val i)) →
      (∀ g ∈ P, α g (π U) = π U) → ∀ g ∈ Q, α g (π U) = π U)
    {x : R} (hx : x ∈ centerIn C) (hFix : ∀ g ∈ P, α g x = x) :
    ∀ g ∈ Q, α g x = x := by
  obtain ⟨U, V, k, l, _, _, hU, hV, hu, hv, hx⟩ :=
    fixed_parts_of_center d Ω φ n r T C hC P hx hFix
  intro g hg
  rw [hx, (α g).map_add, action_smul, action_smul, action_smul,
    hBox U hU hu g hg, hBox V hV hv g hg]

theorem scalar_of_fixed (C : Subring (RingQuotient d (Ω : Filter ℕ)))
    (hC : HasInternalRankModel d n r T (Ω : Filter ℕ) C) (P : Subgroup G)
    (hBox : ∀ U : BSeq d, (∀ i, coefficientBox d (A d n r T) i (U.val i)) →
      (∀ g ∈ P, α g (π U) = π U) → ∃ c : ℂ, π U = c • (1 : R))
    {x : R} (hx : x ∈ centerIn C) (hFix : ∀ g ∈ P, α g x = x) :
    ∃ c : ℂ, x = c • (1 : R) := by
  obtain ⟨U, V, k, l, _, _, hU, hV, hu, hv, hx⟩ :=
    fixed_parts_of_center d Ω φ n r T C hC P hx hFix
  obtain ⟨a, ha⟩ := hBox U hU hu
  obtain ⟨b, hb⟩ := hBox V hV hv
  refine ⟨(k : ℂ) * a + Complex.I * ((l : ℂ) * b), ?_⟩
  rw [hx, ha, hb, add_smul]
  simp only [smul_smul]

end Papers.LowTotalDegree.BCSHalting.CenterRankClassFixedComplex
