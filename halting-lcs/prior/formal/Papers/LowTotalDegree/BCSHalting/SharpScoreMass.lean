module

public import Papers.LowTotalDegree.RevisedTensor.OuterVector
public import Papers.LowTotalDegree.RevisedTensor.ChallengerCovariance
import Mathlib.Tactic

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting

open Matrix Finset RevisedTensor
open scoped Kronecker ComplexOrder MatrixOrder

variable {N I J : Type*} [Fintype N] [Fintype I] [Fintype J] [DecidableEq N]

omit [DecidableEq N] in
theorem appended_covariance_mass (e : I → Matrix N N ℂ)
    (he : ∀ i, (e i).IsHermitian)
    (hexp : ∀ X : Matrix N N ℂ, (∑ i, (X * e i).trace • e i) = X)
    (U : J → Matrix N N ℂ) (W : I → Matrix N N ℂ)
    (hW : ∀ i, (W i).IsHermitian) (K : Matrix N N ℂ) (hK : K.IsHermitian)
    {P : Matrix I I ℂ} (hP : (∑ i, W i * W i) = covarianceMarginal e P) :
    (∑ j : J × I, rectSquare (U j.1 * K * W j.2)) =
      covGram e K (listGram e U) P := by
  rw [covGram, listGram_marginal e he hexp, ← hP]
  have hh (j : J) (i : I) :
      rectSquare (U j * K * W i) =
      (K * ((U j)ᴴ * U j) * K * (W i * W i)).trace.re := by
    unfold rectSquare
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hK.eq, (hW i).eq]
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm (W i), ← Matrix.mul_assoc _ (W i) (W i)]
    simp only [Matrix.mul_assoc]
  simp only [Fintype.sum_prod_type, hh, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum,
    Complex.re_sum]
  rw [Finset.sum_comm]

omit [Fintype J] in
theorem sharp_challenger_centered_lower [DecidableEq I]
    (e : I → Matrix N N ℂ) {X : Matrix N N ℂ}
    (hX : X.PosDef) (ht : (X * X).trace.re = 1) (Y S P T : Matrix I I ℂ)
    (hP : (X * X - covarianceMarginal e P).PosSemidef)
    (hY : (X * X - covarianceMarginal e Y).PosSemidef)
    (_hm : 1 - (1 / 4096 : ℝ) ≤ covMass e P)
    (hmY : covMass e P - 26 * (1 / 4096 : ℝ) ^ 2 ≤ covMass e Y)
    (hobj : -2 * (1 / 4096 : ℝ) ≤ covarianceObjective e X⁻¹
      (1 / 4096) (Y, S) (P, T)) :
    -28 * (1 / 4096 : ℝ) ≤
      weightedScore (fun x : I × (I × (N × N)) =>
        pairProduct e X⁻¹ x.1 x.2.1 x.2.2.1 x.2.2.2) Y S P T -
      covGram e X⁻¹ Y P / 2 := by
  have hg := state_mixed_trace_lower hX ht hP hY
  change covMass e Y + covMass e P - 1 ≤ covGram e X⁻¹ Y P at hg
  simp only [covarianceObjective] at hobj
  linarith only [hg, hobj, _hm, hmY]

omit [Fintype J] [DecidableEq N] in
open scoped Classical in
theorem checkedPair_rotation_gram {Q A : Type*} [Fintype Q] [Fintype A] [DecidableEq I]
    (e W : I → Matrix N N ℂ) (R : Matrix N N ℂ) (p : Q → ℝ)
    (L : Q → A → Matrix N N ℂ) (U : Matrix I I ℂ)
    (hU : ∀ i j, (U i j).im = 0) (hUr : U * Uᴴ = 1) (n : ℕ) :
    let Z := rotateList U W
    let V (j : CheckPath Q A Unit n × (I × I)) := checkAlong p L n j.1
      (Z j.2.1 * R * Z j.2.2)
    listGram e V = listGram e (checkedListPower p L (fun z : I × I => W z.1 * R * W z.2) n) := by
  let H := CheckPath Q A Unit n
  let C := (1 : Matrix H H ℂ) ⊗ₖ (U ⊗ₖ U)
  let V (j : H × (I × I)) := checkAlong p L n j.1 (W j.2.1 * R * W j.2.2)
  have hc (i j : H × (I × I)) : (C i j).im = 0 := by
    obtain ⟨a, i, k⟩ := i
    obtain ⟨b, j, l⟩ := j
    by_cases hab : a = b
    all_goals simp [C, hab, Complex.mul_im, hU]
  have hunit : C * Cᴴ = 1 := by
    simp only [C, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, hUr, Matrix.one_kronecker_one]
  dsimp only
  rw [← rotate_checked_history p L W R U n]
  change listGram e (rotateList C V) = _
  unfold listGram
  rw [listCoordinate_real_mix_indices _ _ _ hc, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc C Cᴴ, hunit, Matrix.one_mul]
  change listGram e V = _
  have heq : V = checkedListPower p L (fun z : I × I => W z.1 * R * W z.2) n ∘
      (checkPathEquiv (Q := Q) (A := A) (I := I × I) n).symm := by
    funext j
    rw [Function.comp_apply, checkedListPower_history]
    have hh := (checkPathEquiv (Q := Q) (A := A) (I := I × I) n).apply_symm_apply j
    have h₁ := congrArg Prod.fst hh
    have h₂ := congrArg Prod.snd hh
    change checkPathHistory n _ = j.1 at h₁
    change checkPathInput n _ = j.2 at h₂
    rw [h₁, h₂]
  rw [heq, listGram_reindex]
  rfl

end Papers.LowTotalDegree.BCSHalting
