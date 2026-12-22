module

public import Papers.LowTotalDegree.RevisedTensor.ChallengerMix
import Mathlib.Tactic

/-! Coefficient matrices for checked product lists, with the check histories left intact. -/

@[expose] public section
namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset
open scoped Kronecker ComplexOrder MatrixOrder

variable {N I H : Type*} [Fintype N] [Fintype I] [Fintype H]
  [DecidableEq H] [DecidableEq I]

/-- First product index; history and the second index are unchanged. -/
noncomputable def historySlotOne (F : Matrix I I ℂ) : Matrix (H × (I × I)) (H × (I × I)) ℂ :=
  (1 : Matrix H H ℂ) ⊗ₖ (F ⊗ₖ (1 : Matrix I I ℂ))

/-- Second product index; history and the first index are unchanged. -/
noncomputable def historySlotTwo (F : Matrix I I ℂ) : Matrix (H × (I × I)) (H × (I × I)) ℂ :=
  (1 : Matrix H H ℂ) ⊗ₖ ((1 : Matrix I I ℂ) ⊗ₖ F)

omit [Fintype I] [Fintype H] in
theorem historySlotOne_real (F : Matrix I I ℂ) (hF : ∀ i j, (F i j).im = 0) :
    ∀ i j, ((historySlotOne (H := H) F) i j).im = 0 := by
  rintro ⟨h, i, j⟩ ⟨k, a, b⟩
  by_cases h₁ : h = k <;> by_cases h₂ : j = b <;>
    simp [historySlotOne, h₁, h₂, hF]

omit [Fintype I] [Fintype H] in
theorem historySlotTwo_real (F : Matrix I I ℂ) (hF : ∀ i j, (F i j).im = 0) :
    ∀ i j, ((historySlotTwo (H := H) F) i j).im = 0 := by
  rintro ⟨h, i, j⟩ ⟨k, a, b⟩
  by_cases h₁ : h = k <;> by_cases h₂ : i = a <;>
    simp [historySlotTwo, h₁, h₂, hF]

omit [Fintype N] in
theorem rotate_historySlotOne (U : H × (I × I) → Matrix N N ℂ) (F : Matrix I I ℂ)
    (h : H) (i j : I) :
    rotateList (historySlotOne F) U (h, i, j) = ∑ a, F a i • U (h, a, j) := by
  simp [rotateList, historySlotOne, Fintype.sum_prod_type, Matrix.one_apply, ite_smul,
    Finset.sum_ite_irrel]

omit [Fintype N] in
theorem rotate_historySlotTwo (U : H × (I × I) → Matrix N N ℂ) (F : Matrix I I ℂ)
    (h : H) (i j : I) :
    rotateList (historySlotTwo F) U (h, i, j) = ∑ b, F b j • U (h, i, b) := by
  simp [rotateList, historySlotTwo, Fintype.sum_prod_type, Matrix.one_apply, ite_smul,
    Finset.sum_ite_irrel]

theorem historySlotOne_gram (F : Matrix I I ℂ) :
    historySlotOne (H := H) F * (historySlotOne F)ᴴ = historySlotOne (F * Fᴴ) := by
  simp [historySlotOne, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]

theorem historySlotTwo_gram (F : Matrix I I ℂ) :
    historySlotTwo (H := H) F * (historySlotTwo F)ᴴ = historySlotTwo (F * Fᴴ) := by
  simp [historySlotTwo, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]

omit [Fintype I] [DecidableEq I] in
theorem checkAlong_adjoint {Q A : Type*} (p : Q → ℝ) (L : Q → A → Matrix N N ℂ)
    (W : Matrix N N ℂ) (n : ℕ) (h : CheckPath Q A Unit n) :
    checkAlong p L n h Wᴴ = (checkAlong p L n h W)ᴴ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (√(p h.1) : ℂ) • (L h.1 h.2.1 * checkAlong p L n h.2.2 Wᴴ *
      (L h.1 h.2.1)ᴴ) =
      ((√(p h.1) : ℂ) • (L h.1 h.2.1 * checkAlong p L n h.2.2 W *
        (L h.1 h.2.1)ᴴ))ᴴ
    rw [ih]
    simp [Matrix.mul_assoc]

omit [Fintype I] [DecidableEq I] in
theorem listCoordinate_real_mix_indices {J : Type*} [Fintype J] (e : I → Matrix N N ℂ)
    (W : J → Matrix N N ℂ) (F : Matrix J J ℂ) (hF : ∀ i j, (F i j).im = 0) :
    listCoordinate e (rotateList F W) = listCoordinate e W * F := by
  ext i j
  have hr (k : J) : star (F k j) = F k j := by
    apply Complex.ext
    · simp
    · simp [hF]
  simp only [listCoordinate, Matrix.of_apply, rotateList, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_smul, hr, Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul, Matrix.mul_apply]
  exact sum_congr rfl fun k _ => mul_comm _ _

set_option maxHeartbeats 600000 in
-- The reindexed product histories and rectangular Gram are elaborated together.
open scoped Classical in
/-- The covariance of the actual union of the mixed checked list and its adjoints. -/
theorem checked_mixedTest_gram {Q A : Type*} [Fintype Q] [Fintype A]
    (e : I → Matrix N N ℂ) (p : Q → ℝ) (L : Q → A → Matrix N N ℂ)
    (W : I → Matrix N N ℂ) (hW : ∀ i, (W i).IsHermitian)
    {R : Matrix N N ℂ} (hR : R.IsHermitian)
    (F : Matrix I I ℂ) (hF : ∀ i j, (F i j).im = 0) (n : ℕ) :
    let B := rotateList F W
    let V := checkedListPower p L (fun z : I × I => B z.1 * R * W z.2) n
    let U := listCoordinate e (fun z : CheckPath Q A Unit n × (I × I) =>
      checkAlong p L n z.1 (W z.2.1 * R * W z.2.2))
    listGram e (mixedTestFamily V) =
      U * (historySlotOne (F * Fᴴ) + historySlotTwo (F * Fᴴ)) * Uᴴ := by
  classical
  let B := rotateList F W
  let V := checkedListPower p L (fun z : I × I => B z.1 * R * W z.2) n
  let Wc (z : CheckPath Q A Unit n × (I × I)) :=
    checkAlong p L n z.1 (W z.2.1 * R * W z.2.2)
  let U := listCoordinate e Wc
  let E : CheckPath Q A Unit n × (I × I) ≃ CheckPath Q A (I × I) n :=
    (checkPathEquiv n).symm
  let Er := (Equiv.prodCongr (.refl (CheckPath Q A Unit n)) (Equiv.prodComm I I)).trans E
  have hB (i : I) : (B i).IsHermitian := rotateList_hermitian F hF W hW i
  have h₁ : V ∘ E = rotateList (historySlotOne F) Wc := by
    funext ⟨h, i, j⟩
    change checkedListPower p L (fun z : I × I => B z.1 * R * W z.2) n
      (checkPathAt n h (i, j)) = _
    rw [checkedListPower_history, checkPathAt_history, checkPathAt_input, rotate_historySlotOne]
    simp only [B, Wc, rotateList, Matrix.sum_mul, Matrix.smul_mul, map_sum, map_smul]
  have h₂ : (fun j => (V j)ᴴ) ∘ Er = rotateList (historySlotTwo F) Wc := by
    funext ⟨h, i, j⟩
    change (checkedListPower p L (fun z : I × I => B z.1 * R * W z.2) n
      (checkPathAt n h (j, i)))ᴴ = _
    rw [checkedListPower_history, checkPathAt_history, checkPathAt_input,
      ← checkAlong_adjoint, rotate_historySlotTwo]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (hB j).eq, (hW i).eq, hR.eq]
    simp only [B, Wc, rotateList, Matrix.mul_sum, Matrix.mul_smul, map_sum, map_smul,
      Matrix.mul_assoc]
  change listGram e (mixedTestFamily V) =
    U * (historySlotOne (F * Fᴴ) + historySlotTwo (F * Fᴴ)) * Uᴴ
  rw [mixedTestFamily, listGram_union, ← listGram_reindex e V E,
    ← listGram_reindex e (fun j => (V j)ᴴ) Er, h₁, h₂]
  unfold listGram
  rw [listCoordinate_real_mix_indices e _ _ (historySlotOne_real F hF),
    listCoordinate_real_mix_indices e _ _ (historySlotTwo_real F hF)]
  change U * historySlotOne F * (U * historySlotOne F)ᴴ +
    U * historySlotTwo F * (U * historySlotTwo F)ᴴ = _
  rw [← historySlotOne_gram F, ← historySlotTwo_gram F]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul]

omit [DecidableEq I] in
theorem checked_pair_gram_history {Q A : Type*} [Fintype Q] [Fintype A]
    (e : I → Matrix N N ℂ) (p : Q → ℝ) (L : Q → A → Matrix N N ℂ)
    (W : I → Matrix N N ℂ) (R : Matrix N N ℂ) (n : ℕ) :
    let U := listCoordinate e (fun z : CheckPath Q A Unit n × (I × I) =>
      checkAlong p L n z.1 (W z.2.1 * R * W z.2.2))
    listGram e (checkedListPower p L (fun z : I × I => W z.1 * R * W z.2) n) = U * Uᴴ := by
  let V := checkedListPower p L (fun z : I × I => W z.1 * R * W z.2) n
  let E : CheckPath Q A Unit n × (I × I) ≃ CheckPath Q A (I × I) n :=
    (checkPathEquiv n).symm
  have h : V ∘ E = fun z => checkAlong p L n z.1 (W z.2.1 * R * W z.2.2) := by
    funext ⟨h, i, j⟩
    change checkedListPower p L (fun z : I × I => W z.1 * R * W z.2) n
      (checkPathAt n h (i, j)) = _
    rw [checkedListPower_history, checkPathAt_history, checkPathAt_input]
  simpa only [h, listGram] using (listGram_reindex e V E).symm

end Papers.LowTotalDegree.RevisedTensor
