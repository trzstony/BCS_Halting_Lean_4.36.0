module
public import Papers.LowTotalDegree.BCSHalting.ALTContractionLift
public import Papers.LowTotalDegree.BCSHalting.ALTHermitianLipschitz
import Mathlib.Tactic

/-! A multiplier-bounded representative can be scaled to a contraction
by one nonzero scalar. A single occupied column suffices to convert
the Frobenius multiplier bound to the vector Gram inequality. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialContractionCoordinates
open Matrix Filter ALTHermitianLipschitz TracialMatrixQuotient ALTContractionLift
open ALTSignedMatrixFamily
open scoped Matrix.Norms.Frobenius ComplexOrder

variable {m : Type} [Fintype m] [DecidableEq m]
local notation "M" => Matrix m m ℂ

private def col (j : m) (x : m → ℂ) : M :=
  Matrix.of fun i l => if l = j then x i else 0

private theorem col_left (j : m) (A : M) (x : m → ℂ) :
    A * col j x = col j (A *ᵥ x) := by
  ext i l
  rw [Matrix.mul_apply]
  by_cases h : l = j <;> simp [col, h, Matrix.mulVec, dotProduct]

private theorem col_norm (j : m) (x : m → ℂ) :
    ‖col j x‖ ^ 2 = ∑ i, Complex.normSq (x i) := by
  rw [frobenius_sq_entries]
  exact Finset.sum_congr rfl (fun i _ => by simp [col, apply_ite Complex.normSq])

omit [DecidableEq m] in
private theorem dot_re (x : m → ℂ) :
    (star x ⬝ᵥ x).re = ∑ i, Complex.normSq (x i) := by
  unfold dotProduct
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  change ((star (x i)) * x i).re = _
  rw [mul_comm]
  change (x i * (starRingEnd ℂ) (x i)).re = _
  rw [Complex.mul_conj, Complex.ofReal_re]

theorem gram_of_frobenius_left (A : M) (hA : ∀ X : M, ‖A * X‖ ≤ ‖X‖) :
    (1 - Aᴴ * A).PosSemidef := by
  by_cases h : Nonempty m
  · let j : m := Classical.choice h
    have hHerm : (1 - Aᴴ * A).IsHermitian :=
      isHermitian_one.sub (isHermitian_conjTranspose_mul_self A)
    apply PosSemidef.of_dotProduct_mulVec_nonneg hHerm
    intro x
    rw [sub_mulVec, one_mulVec, dotProduct_sub, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
    have hRe := pow_le_pow_left₀ (norm_nonneg (A * col j x)) (hA (col j x)) 2
    rw [col_left, col_norm, col_norm, ← dot_re, ← dot_re] at hRe
    refine Complex.nonneg_iff.mpr ⟨?_, ?_⟩
    · rw [Complex.sub_re]
      linarith only [hRe]
    · have hi (y : m → ℂ) : (star y ⬝ᵥ y).im = 0 :=
        (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg y)).2.symm
      rw [Complex.sub_im, hi, hi, sub_zero]
  · let _ : IsEmpty m := not_nonempty_iff.mp h
    have he : (1 - Aᴴ * A : M) = 0 := Subsingleton.elim _ _
    rw [he]
    exact PosSemidef.zero

variable (dim : ℕ → ℕ)

theorem exists_scaled_gram (A : BSeq dim) :
    ∃ t : ℝ, 0 < t ∧
      ∀ i, (1 - ((t : ℂ) • A.val i)ᴴ * ((t : ℂ) • A.val i)).PosSemidef ∧
        (1 - ((t : ℂ) • A.val i) * ((t : ℂ) • A.val i)ᴴ).PosSemidef := by
  obtain ⟨K, hK, hA⟩ := A.property
  let t : ℝ := (K + 1)⁻¹
  have ht : 0 < t := inv_pos.mpr (by linarith)
  have tK : t * K ≤ 1 := by
    dsimp [t]
    rw [inv_mul_eq_div, div_le_iff₀ (by linarith : 0 < K + 1), one_mul]
    linarith
  refine ⟨t, ht, fun i => ?_⟩
  let S := (t : ℂ) • A.val i
  have hl (X : TracialMatrixQuotient.M dim i) : ‖S * X‖ ≤ ‖X‖ := by
    change ‖((t : ℂ) • A.val i) * X‖ ≤ ‖X‖
    rw [smul_mul_assoc, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.le]
    have h₁ := mul_le_mul_of_nonneg_left (hA i X).1 ht.le
    have h₂ := mul_le_mul_of_nonneg_right tK (norm_nonneg X)
    rw [mul_assoc, one_mul] at h₂
    exact h₁.trans h₂
  exact ⟨gram_of_frobenius_left S hl, opposite_contraction S (gram_of_frobenius_left S hl)⟩

end Papers.LowTotalDegree.BCSHalting.TracialContractionCoordinates
