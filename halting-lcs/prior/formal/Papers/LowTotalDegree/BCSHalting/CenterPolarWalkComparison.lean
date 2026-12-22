module
public import Papers.LowTotalDegree.BCSHalting.CenterHeldAgreement
import Mathlib.Tactic

/-! The actual one-generator held walk and polar-compressed center
action differ on bounded real center coefficients by the polar error
and the square root of outgoing mass. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterPolarWalkComparison
open Matrix Finset CenterSignRounding CenterMarkovWalk CenterMarkovBoundary
open HeldWalkError WeightedCutBoundary CornerPolarConjugation CenterHeldAgreement
open CornerWordTransport
open scoped Matrix.Norms.Frobenius ComplexOrder BigOperators
variable {J n : Type} [Fintype J] [DecidableEq J] [Fintype n] [DecidableEq n]
variable (A : Atoms J n)
local notation "M" => Matrix n n ℂ

def compressed (U : unitary M) (s : J → Bool) (f : J → ℝ) : M :=
  cutProj A s * ((U : M) * form A f * (U : M)ᴴ) * cutProj A s

def heldOneCoeff (U : unitary M) (s : J → Bool) (f : J → ℝ) (i : J) : ℝ :=
  coeff A (compressed A U s f) i + holding (weight A) (overlap A U) s f i

theorem weighted_held_coeff (U : unitary M) (s : J → Bool) (f : J → ℝ)
    (hs : ∀ j, s j = false → f j = 0) (i : J) :
    weight A i * heldOneCoeff A U s f i =
      if s i = true then
        (∑ j, if s j = true then overlap A U i j * f j else 0) +
          exitWeight (overlap A U) s i * f i
      else 0 := by
  rw [heldOneCoeff, compressed, coeff_cut, holding]
  by_cases hi : s i = true
  · rw [ite_eq_left hi, ite_eq_left hi, ite_eq_left hi, mul_add]
    have hc : (∑ j, if s j = true then overlap A U i j * f j else 0) =
        ∑ j, overlap A U i j * f j := by
      apply sum_congr rfl
      intro j _
      by_cases hj : s j = true
      · simp [hj]
      · simp [hj, hs j (Bool.eq_false_iff.mpr hj)]
    rw [hc, ← weight_mul_center_coeff]
    congr 1
    by_cases hμ : weight A i = 0
    · have hn : exitWeight (overlap A U) s i = 0 := le_antisymm
        ((exit_le (weight A) (overlap A U) s (overlap_nonneg A U) (overlap_rows A U) i).trans
          (le_of_eq hμ))
        (exit_nonneg (overlap A U) s (overlap_nonneg A U) i)
      simp [hμ, hn]
    · rw [← mul_assoc, mul_div_cancel₀ _ hμ]
  · simp [hi]

theorem held_difference (U : unitary M) (s : J → Bool) (f : J → ℝ)
    (hf : ∀ i, |f i| ≤ 1) :
    ‖form A (heldOneCoeff A U s f) - center A (compressed A U s f)‖ ≤
      Real.sqrt (boundary (overlap A U) s) := by
  rw [center, form_sub]
  have he : (fun i => heldOneCoeff A U s f i - coeff A (compressed A U s f) i) =
      holding (weight A) (overlap A U) s f := by
    funext i
    exact add_sub_cancel_left _ _
  rw [he]
  have hb := holding_cost (weight A) (overlap A U) s f
    (overlap_nonneg A U) (overlap_rows A U) hf
  rw [← norm_sq_form] at hb
  exact (Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans hb)).mpr hb

theorem form_contraction (f : J → ℝ) (hf : ∀ i, |f i| ≤ 1) :
    (1 - (form A f)ᴴ * form A f).PosSemidef ∧
      (1 - form A f * (form A f)ᴴ).PosSemidef := by
  let hp := (form_hermitian A f).eq
  rw [hp, form_mul]
  have hq : (1 - form A (fun i => f i * f i)).PosSemidef := by
    rw [← form_one A, form_sub]
    unfold form
    apply posSemidef_sum
    intro j _
    have hP := Matrix.posSemidef_conjTranspose_mul_self (A.p j)
    rw [(A.hermitian j).eq, p_sq] at hP
    have hff : f j * f j ≤ 1 := by
      rw [← pow_two, ← sq_abs (f j)]
      simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hf j) 2
    exact hP.smul (by exact_mod_cast sub_nonneg.mpr hff :
      (0 : ℂ) ≤ ((1 - f j * f j : ℝ) : ℂ))
  exact ⟨hq, hq⟩

theorem held_vs_polar (U : unitary M) (s : J → Bool) (f : J → ℝ)
    (hf : ∀ i, |f i| ≤ 1) (V : CornerUnitary (cutProj A s)) :
    ‖form A (heldOneCoeff A U s f) - center A (V.val * form A f * V.valᴴ)‖ ≤
      Real.sqrt (boundary (overlap A U) s) +
        2 * ‖cutProj A s * (U : M) - V.val‖ := by
  obtain ⟨hl, hr⟩ := form_contraction A f hf
  have hp := center_compressed_conjugation A (cutProj A s) (form A f)
    (cutProj_hermitian A s) (cutProj_sq A s) hl hr U V
  have ht := dist_triangle (form A (heldOneCoeff A U s f))
    (center A (compressed A U s f)) (center A (V.val * form A f * V.valᴴ))
  simp only [dist_eq_norm] at ht
  exact ht.trans (add_le_add (held_difference A U s f hf) hp)

end Papers.LowTotalDegree.BCSHalting.CenterPolarWalkComparison
