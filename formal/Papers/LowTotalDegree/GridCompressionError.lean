module

public import Papers.LowTotalDegree.GridM3Bridge
import Mathlib.Tactic

/-! The support-compression costs appearing in the grid appendix's
`Θ_p + 2 √d(Z)` estimate. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset RevisedTensor
open scoped ComplexOrder MatrixOrder BigOperators

variable {H N K T A : Type*}
  [Fintype H] [Fintype N] [Fintype K] [Fintype T] [Fintype A]

omit [Fintype H] [Fintype T] [Fintype A] in
/-- The part of an effect leaving the support has Gram matrix bounded by
the compressed effect-minus-square. No commutation with the support is assumed. -/
theorem compression_leakage_gram [DecidableEq K]
    (J : Matrix N K ℂ) (hJ : Jᴴ * J = 1)
    (M : Matrix N N ℂ) (hM : M.IsHermitian) (hM2 : (M - M * M).PosSemidef) :
    let M' := Jᴴ * M * J
    (M' - M' * M' - (M * J - J * M')ᴴ * (M * J - J * M')).PosSemidef := by
  dsimp only
  let B := Jᴴ * M * J
  have hB : Bᴴ = B := by
    simp only [B, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hM.eq, Matrix.mul_assoc]
  have he : (M * J - J * B)ᴴ * (M * J - J * B) = Jᴴ * (M * M) * J - B * B := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hM.eq, hB,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    have h1 : Jᴴ * (M * (J * B)) = B * B := by simp only [B, Matrix.mul_assoc]
    have h2 : B * (Jᴴ * (M * J)) = B * B := by simp only [B, Matrix.mul_assoc]
    have h3 : B * (Jᴴ * (J * B)) = B * B := by rw [← Matrix.mul_assoc Jᴴ J B, hJ, Matrix.one_mul]
    rw [h1, h2, h3]
    abel
  change (B - B * B - (M * J - J * B)ᴴ * (M * J - J * B)).PosSemidef
  rw [he, show B - B * B - (Jᴴ * (M * M) * J - B * B) = Jᴴ * (M - M * M) * J by
    simp only [B, Matrix.mul_sub, Matrix.sub_mul]; abel]
  exact hM2.conjTranspose_mul_mul_same J

omit [Fintype N] [Fintype H] [Fintype T] [Fintype A] in
/-- Replacing a compressed effect by its positive square root costs at most
its own nonprojection defect. -/
theorem effect_to_root_gram [DecidableEq K] (M : Matrix K K ℂ)
    (hM : M.PosSemidef) (hcap : (1 - M).PosSemidef) :
    (M - M * M - (M - CFC.sqrt M)ᴴ * (M - CFC.sqrt M)).PosSemidef := by
  let K' := CFC.sqrt M
  have hKsq : K' * K' = M := CFC.sqrt_mul_sqrt_self M hM.nonneg
  have hKsym : K'ᴴ = K' := (CFC.sqrt_nonneg M).posSemidef.isHermitian.eq
  have hcomm : K' * M = M * K' := by
    conv_lhs => rw [← hKsq, ← Matrix.mul_assoc]
    rw [hKsq]
  change (M - M * M - (M - K')ᴴ * (M - K')).PosSemidef
  rw [show M - M * M - (M - K')ᴴ * (M - K') = 2 • (M * K' - M * M) by
    simp only [Matrix.conjTranspose_sub, hKsym, hM.isHermitian.eq, Matrix.sub_mul,
      Matrix.mul_sub, hKsq, hcomm, two_nsmul]
    abel]
  rw [two_nsmul]
  have h := effect_sqrt_cube_dominates_square hM hcap
  exact h.add h

omit [Fintype H] [Fintype T] [Fintype A] in
/-- Multiplication of each summand by the rectangular compression isometry
does not change its Hilbert–Schmidt norm. -/
theorem rectSquare_mul_support_iso [DecidableEq K]
    (J : Matrix N K ℂ) (hJ : Jᴴ * J = 1) (Y : Matrix K K ℂ) :
    rectSquare (J * Y) = rectSquare Y := by
  simp only [rectSquare, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Jᴴ J Y, hJ, Matrix.one_mul]

/-- Combining the two support costs with the original dilation error has
exactly the local constant needed for the ordered-pair lift budget. -/
theorem compressed_local_cost [DecidableEq N] [DecidableEq K]
    (J : Matrix N K ℂ) (hJ : Jᴴ * J = 1)
    (V : T → Matrix H N ℂ) (hV : ∀ t, (V t)ᴴ * V t = 1)
    (E : T → A → Matrix H H ℂ) (M : T → A → Matrix N N ℂ)
    (Z : Matrix K K ℂ) {θ d : ℝ} :
    let B := fun t a => Jᴴ * M t a * J
    meanHS (fun t a => localDilationError (V t) (E t a) (M t a) * J * Z) ≤ θ →
    meanHS (fun t a => (M t a * J - J * B t a) * Z) ≤ √d →
    meanHS (fun t a => (B t a - CFC.sqrt (B t a)) * Z) ≤ √d →
    meanHS (fun t a => localDilationError (V t * J) (E t a) (CFC.sqrt (B t a)) * Z) ≤
      θ + 2 * √d := by
  dsimp only
  intro h₁ h₂ h₃
  let B t a := Jᴴ * M t a * J
  let U t a := localDilationError (V t) (E t a) (M t a) * J * Z
  let P t a := (M t a * J - J * B t a) * Z
  let R t a := (B t a - CFC.sqrt (B t a)) * Z
  let P' t a := V t * P t a
  let R' t a := (V t * J) * R t a
  have he t a :
      localDilationError (V t * J) (E t a) (CFC.sqrt (B t a)) * Z = U t a + P' t a + R' t a := by
    simp only [U, P', P, R', R, localDilationError, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_assoc]
    abel
  change meanHS (fun t a => localDilationError (V t * J) (E t a) (CFC.sqrt (B t a)) * Z) ≤ _
  simp only [he]
  have hP : meanHS P' = meanHS P := by
    have h (t : T) (a : A) : rectSquare (V t * P t a) = rectSquare (P t a) := by
      simp only [rectSquare, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (V t)ᴴ (V t) (P t a), hV t, Matrix.one_mul]
    simp only [P', meanHS, h]
  have hVJ (t : T) : (V t * J)ᴴ * (V t * J) = 1 := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (V t)ᴴ (V t) J, hV t, Matrix.one_mul, hJ]
  have hR : meanHS R' = meanHS R := by
    simp only [R', meanHS, rectSquare_mul_support_iso _ (hVJ _)]
  have hh := meanHS_add (fun t a => U t a + P' t a) R'
  have hh' := meanHS_add U P'
  rw [hP] at hh'
  rw [hR] at hh
  change meanHS U ≤ _ at h₁
  change meanHS P ≤ _ at h₂
  change meanHS R ≤ _ at h₃
  linarith


omit [Fintype N] [Fintype T] [Fintype A] in
/-- Matrix order on a Gram bound controls the expected norm tested on a
Hermitian state root, with the ordinary trace used in the appendix. -/
theorem rectSquare_le_gram_trace (U : Matrix H K ℂ) (D Z : Matrix K K ℂ)
    (hZ : Z.IsHermitian) (h : (D - Uᴴ * U).PosSemidef) :
    rectSquare (U * Z) ≤ ((Z * Z) * D).trace.re := by
  have ht := (Complex.nonneg_iff.mp (h.conjTranspose_mul_mul_same Z).trace_nonneg).1
  rw [hZ.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re] at ht
  have hpos := sub_nonneg.mp ht
  unfold rectSquare
  rw [Matrix.conjTranspose_mul, hZ.eq]
  simp only [Matrix.mul_assoc] at hpos ⊢
  refine hpos.trans_eq ?_
  rw [← Matrix.mul_assoc Z D Z, Matrix.trace_mul_comm (Z * D) Z]

omit [Fintype T] [Fintype A] in
/-- Domination of the residual state by the original state pays for restricting
the dilation error to the support. -/
theorem residual_state_error_le (U : Matrix H N ℂ) (J : Matrix N K ℂ)
    (Z : Matrix K K ℂ) (X : Matrix N N ℂ) (hZ : Z.IsHermitian) (hX : X.IsHermitian)
    (h : (X * X - J * (Z * Z) * Jᴴ).PosSemidef) :
    rectSquare (U * J * Z) ≤ rectSquare (U * X) := by
  have ht := (Complex.nonneg_iff.mp (h.mul_mul_conjTranspose_same U).trace_nonneg).1
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re] at ht
  have hp := sub_nonneg.mp ht
  simpa only [rectSquare_trace_output, Matrix.conjTranspose_mul, hX.eq, hZ.eq, Matrix.mul_assoc]
    using hp

omit [Fintype H] in
/-- Both compressed squared costs are controlled separately by the defect
of the compressed measurement. No multiplicative loss is introduced. -/
theorem compressed_costs_le_defect [DecidableEq K]
    (p : T → ℝ) (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1)
    (J : Matrix N K ℂ) (hJ : Jᴴ * J = 1)
    (M : T → A → Matrix N N ℂ) (hM : ∀ t a, (M t a).IsHermitian)
    (hM2 : ∀ t a, (M t a - M t a * M t a).PosSemidef)
    {Z : Matrix K K ℂ} (hZ : Z.IsHermitian) :
    let B := fun t a => Jᴴ * M t a * J
    (∀ t a, (B t a).PosSemidef) →
    (∀ t a, (1 - B t a).PosSemidef) →
    (∀ t, ∑ a, B t a = 1) →
    (∑ t, p t * ∑ a, rectSquare ((M t a * J - J * B t a) * Z)) ≤ blockDefect p B Z ∧
    (∑ t, p t * ∑ a, rectSquare ((B t a - CFC.sqrt (B t a)) * Z)) ≤ blockDefect p B Z := by
  dsimp only
  let B t a := Jᴴ * M t a * J
  change (∀ t a, (B t a).PosSemidef) → (∀ t a, (1 - B t a).PosSemidef) →
    (∀ t, ∑ a, B t a = 1) → _
  intro hB hb hBsum
  let RHS := ∑ t, p t * ∑ a, ((Z * Z) * (B t a - B t a * B t a)).trace.re
  have hRHS : RHS ≤ blockDefect p B Z := by
    have h := block_nonprojective_budget p hp1 hp B (fun t a => (hB t a).isHermitian) hBsum hZ
    simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
      Complex.re_sum, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at h
    simpa only [RHS, Finset.mul_sum] using h
  constructor
  · refine le_trans ?_ hRHS
    exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (sum_le_sum fun a _ =>
      rectSquare_le_gram_trace _ _ _ hZ (compression_leakage_gram J hJ _ (hM t a) (hM2 t a))) (hp t)
  · refine le_trans ?_ hRHS
    exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (sum_le_sum fun a _ =>
      rectSquare_le_gram_trace _ _ _ hZ (effect_to_root_gram _ (hB t a) (hb t a))) (hp t)

end Papers.LowTotalDegree.Grid
