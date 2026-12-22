module

public import Papers.LowTotalDegree.BCSHalting.ALTLazyMatrixDecay
import Mathlib.Tactic

/-! Actual finite Schwarz inequality for ALT smoothing. A finite variance
identity for the explicit unitary average replaces generic Kraus or
complete-positivity infrastructure. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTActualSchwarz

open Matrix Finset ALTHermitianCoarea ALTMatrixSmoothing ALTLazyMatrixDecay
open scoped ComplexOrder MatrixOrder

variable {d J k : Type} [Fintype d] [DecidableEq d] [Fintype J] [Nonempty J]
  [Fintype k] [Nonempty k]
local notation "M" => Matrix d d ℂ

def avg (f : J → M) : M := (Fintype.card J : ℝ)⁻¹ • ∑ j, f j

omit [DecidableEq d] in
theorem finite_schwarz (f : J → M) :
    (avg f)ᴴ * avg f ≤ avg (fun j => (f j)ᴴ * f j) := by
  classical
  let c : ℝ := Fintype.card J
  have hc : 0 < c := by dsimp [c]; positivity
  let Y := avg f
  have he : (∑ j, f j) = c • Y := by
    dsimp [Y, avg, c]
    rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  have h :
      (∑ j, (f j - Y)ᴴ * (f j - Y)) =
        (∑ j, (f j)ᴴ * f j) - c • (Yᴴ * Y) := by
    simp only [Matrix.conjTranspose_sub, Matrix.mul_sub, Matrix.sub_mul, sum_sub_distrib]
    rw [← Matrix.mul_sum, ← Matrix.sum_mul, ← Matrix.conjTranspose_sum, he]
    simp only [Matrix.conjTranspose_smul, star_trivial, mul_smul_comm, smul_mul_assoc, sum_const,
      card_univ, ← Nat.cast_smul_eq_nsmul ℝ]
    abel
  have hp := posSemidef_sum (Finset.univ : Finset J) fun j _ =>
    Matrix.posSemidef_conjTranspose_mul_self (f j - Y)
  rw [h] at hp
  have hq := hp.smul (inv_nonneg.mpr hc.le)
  rw [smul_sub, smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at hq
  exact Matrix.le_iff.mpr hq

def sample (U : k → unitary M) (X : M) (j : (k × Bool) × Bool) : M :=
  if j.2 then conjMap (pair U j.1) X else X

theorem transition_eq_avg (U : k → unitary M) (X : M) :
    transition U X = avg (sample U X) := by
  rw [transition_sum_midpoints, avg]
  simp only [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
  have h : 4 * (Fintype.card k : ℝ) = (Fintype.card k : ℝ) * 2 * 2 := by ring
  rw [h]
  apply congrArg (((Fintype.card k : ℝ) * 2 * 2)⁻¹ • ·)
  conv_rhs => rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  simp [sample, add_comm]

omit [Fintype k] [Nonempty k] in
theorem sample_gram (U : k → unitary M) (X : M) (j : (k × Bool) × Bool) :
    (sample U X j)ᴴ * sample U X j = sample U (Xᴴ * X) j := by
  by_cases h : j.2
  · simp only [sample, ite_eq_left h]
    change (star ((basis (pair U j.1)) X)) * ((basis (pair U j.1)) X) =
      (basis (pair U j.1)) ((star X) * X)
    rw [← map_star, ← map_mul]
  · simp only [sample, ite_eq_right h]

theorem transition_schwarz (U : k → unitary M) (X : M) :
    (transition U X)ᴴ * transition U X ≤ transition U (Xᴴ * X) := by
  rw [transition_eq_avg U X, transition_eq_avg U (Xᴴ * X), ← show
    (fun j => (sample U X j)ᴴ * sample U X j) = sample U (Xᴴ * X) from
      funext (sample_gram U X)]
  exact finite_schwarz _

omit [Nonempty k] in
theorem transition_mono (U : k → unitary M) {A B : M} (h : A ≤ B) :
    transition U A ≤ transition U B := by
  apply Matrix.le_iff.mpr
  rw [← map_sub]
  exact transition_pos U _ (Matrix.le_iff.mp h)

theorem power_schwarz (U : k → unitary M) (N : ℕ) (X : M) :
    ((transition U ^ N) X)ᴴ * (transition U ^ N) X ≤
      (transition U ^ N) (Xᴴ * X) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [pow_succ', mul_apply_eq_comp]
    exact (transition_schwarz U _).trans (transition_mono U ih)

theorem transition_preserves_contraction (U : k → unitary M) (X : M)
    (hX : ALTSignedMatrixFamily.Contraction X) :
    ALTSignedMatrixFamily.Contraction (transition U X) := by
  apply Matrix.le_iff.mp
  refine (transition_schwarz U X).trans ?_
  rw [← transition_one U]
  exact transition_mono U (Matrix.le_iff.mpr hX)

theorem power_preserves_contraction (U : k → unitary M) (N : ℕ) (X : M)
    (hX : ALTSignedMatrixFamily.Contraction X) :
    ALTSignedMatrixFamily.Contraction ((transition U ^ N) X) := by
  induction N with
  | zero => exact hX
  | succ N ih => rw [pow_succ', mul_apply_eq_comp]; exact transition_preserves_contraction U _ ih

end Papers.LowTotalDegree.BCSHalting.ALTActualSchwarz
