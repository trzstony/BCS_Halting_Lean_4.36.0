module

public import Papers.LowTotalDegree.BCSHalting.TracialCenterWeakMask
import Mathlib.Tactic

/-! The positive-event spectral cutoff and the limits of its products
with a fixed bounded observable. This works for the weak threshold
and for a margin-exception threshold. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialPositiveSpectralLimit

open Filter Topology UniformSpace CenterSignRounding CenterCoefficientBall TracialMatrixQuotient
open TracialBoundedClosure TracialHilbertAction TracialDenseBounds TracialSignIndicators
open TracialCenterCanonicalSign TracialCenterSoftEnergy TracialCenterWeakMask
open TracialCenterMeanCoefficients TracialCenterCodeSeparation TracialCenterInvariantL2
open scoped Matrix.Norms.Frobenius

variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (dim i)))

def positiveCut (hΩ : (Ω : Filter ℕ) ≤ atTop) (f : ∀ i, J i → ℝ) : E dim Ω :=
  positiveEvent dim Ω (signElement dim Ω Z (canonicalSign dim Ω Z hΩ f))

def positiveSeq (f : ∀ i, J i → ℝ) (n : ℕ) : BSeq dim :=
  (1 / 2 : ℂ) • (1 + softSeq dim Z f ((n : ℝ) + 1))

theorem positiveCut_isEvent (hΩ : (Ω : Filter ℕ) ≤ atTop) (f : ∀ i, J i → ℝ) :
    IsEvent dim Ω (positiveCut dim Ω Z hΩ f) :=
  positive_isEvent dim Ω _ (signElement_star dim Ω Z _) (signElement_self dim Ω Z _)

theorem exists_cut_lift_bounded (hΩ : (Ω : Filter ℕ) ≤ atTop) (f : ∀ i, J i → ℝ) :
    ∃ B : BSeq dim, q dim Ω B = positiveCut dim Ω Z hΩ f ∧ BoundBy dim 1 (1 - B) ∧
      Tendsto (fun n : ℕ => dense dim Ω (positiveSeq dim Z f n)) atTop (𝓝 (dense dim Ω B)) := by
  let a := canonicalSign dim Ω Z hΩ f
  obtain ⟨Y, _, hLocal, hY⟩ := sign_in_box dim Ω Z a
  let B := (1 / 2 : ℂ) • (1 + Y)
  have hB : q dim Ω B = positiveCut dim Ω Z hΩ f := by
    apply Completion.coe_injective (E dim Ω)
    change dense dim Ω ((1 / 2 : ℂ) • (1 + Y)) =
      coeL2 dim Ω ((1 / 2 : ℂ) • (1 + signElement dim Ω Z a))
    rw [dense_affine, hY, TracialConditionalExpectation.coeL2_smul,
      TracialConditionalExpectation.coeL2_add]
    rfl
  have hBound : BoundBy dim 1 (1 - B) := by
    intro i X
    obtain ⟨g, hg, hRep⟩ := hLocal i
    have hForm : (1 - B).val i = form (Z i) (fun j => (1 - g j) / 2) := by
      change 1 - (1 / 2 : ℂ) • (1 + Y.val i) = _
      rw [hRep]
      have hHalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
      calc
        _ = form (Z i) (fun _ => 1) -
            (1 / 2 : ℂ) • (form (Z i) (fun _ => 1) + form (Z i) g) := by
          simp only [form_one]
        _ = _ := by
          rw [hHalf, ← form_add, ← form_smul, form_sub]
          congr 1
          funext j
          ring
    have hFine (j : J i) : |(1 - g j) / 2| ≤ 1 := by
      obtain ⟨hL, hU⟩ := abs_le.mp (hg j)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [hForm, one_mul]
    exact ⟨form_left_contraction (Z i) _ hFine X, form_right_contraction (Z i) _ hFine X⟩
  refine ⟨B, hB, hBound, ?_⟩
  have h := (canonical_tendsto dim Ω Z hΩ f).comp (tendsto_add_atTop_nat 1)
  have h' : Tendsto (fun n : ℕ => dense dim Ω (softSeq dim Z f ((n : ℝ) + 1))) atTop
      (𝓝 (signVector dim Ω Z a)) := by
    apply h.congr
    intro n
    rw [Function.comp_apply, Nat.cast_add, Nat.cast_one]
  have h'' := (tendsto_const_nhds (x := coeL2 dim Ω (1 : E dim Ω))).add h'
  have h''' := (tendsto_const_nhds (x := (1 / 2 : ℂ))).smul h''
  rw [show dense dim Ω B = (1 / 2 : ℂ) • (coeL2 dim Ω 1 + signVector dim Ω Z a) by
    unfold B; rw [dense_affine, hY]]
  exact h'''.congr (fun n => (dense_affine dim Ω _).symm)

theorem exists_cut_lift (hΩ : (Ω : Filter ℕ) ≤ atTop) (f : ∀ i, J i → ℝ) :
    ∃ B : BSeq dim, q dim Ω B = positiveCut dim Ω Z hΩ f ∧
      Tendsto (fun n : ℕ => dense dim Ω (positiveSeq dim Z f n)) atTop (𝓝 (dense dim Ω B)) := by
  obtain ⟨B, hB, _, hT⟩ := exists_cut_lift_bounded dim Ω Z hΩ f
  exact ⟨B, hB, hT⟩

theorem dense_mul_tendsto (X : ℕ → BSeq dim) (Y F : BSeq dim)
    (hF : BoundBy dim 1 F) (hT : Tendsto (fun n => dense dim Ω (X n)) atTop (𝓝 (dense dim Ω Y))) :
    Tendsto (fun n : ℕ => dense dim Ω (X n * F)) atTop (𝓝 (dense dim Ω (Y * F))) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hT ε hε
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  apply (dense_mul_right_contracts dim Ω (X n) Y F hF).trans_lt
  simpa only [dist_eq_norm] using hN n hn

end Papers.LowTotalDegree.BCSHalting.TracialPositiveSpectralLimit
