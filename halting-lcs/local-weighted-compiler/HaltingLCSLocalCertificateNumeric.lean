import HaltingLCSLocalCertificateSized

/-! Applying the local certificates to the rounded unitary assignment. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace HaltingLCS.LocalCertificates

open Finset Papers.LowTotalDegree.BCSHalting
open BaseGame BaseRestrictionGap BaseNormalClosureCertificate BaseWeightedRelators
open HaltingLCSWeightedRounding HaltingLCSLocalSystemWeights SlofstraSixRows
open scoped Matrix.Norms.Frobenius

noncomputable section

variable {X V d : Type} [DecidableEq V] [Fintype d] [DecidableEq d]
variable (D : Layout X V) (L : ∀ x : X, Fin 3 ≃ {j // j ∈ D.support x})
variable (Z : V → U d)

def roundedEval : F V →* U d :=
  FreeGroup.lift (fun j => j.elim (-1) Z)

@[simp] theorem roundedEval_gen (j : V) : roundedEval Z (gen j) = Z j :=
  FreeGroup.lift_apply_of

@[simp] theorem roundedEval_marker : roundedEval Z (marker : F V) = -1 :=
  FreeGroup.lift_apply_of

theorem roundedEval_word {A : Type} (f : A → V) (w : List A) :
    roundedEval Z (HaltingConjugacyWords.eval (gen ∘ f) w) =
      HaltingConjugacyWords.eval (Z ∘ f) w := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [HaltingConjugacyWords.eval_cons, map_mul, Function.comp_apply, roundedEval_gen]
    exact congrArg (Z (f a) * ·) ih

theorem roundedEval_row (x : X) (r : Fin 4) :
    roundedEval Z (relator D L (.inr (x, r))) =
      rowRelator Z (rowName D L x) (D.rhs x) r := by
  unfold relator rowRelator
  rw [map_mul]
  congr 1
  · exact roundedEval_word Z id _
  · cases rowSign (D.rhs x) r <;> simp [signedUnitary]

theorem roundedEval_square (hSq : ∀ j, Z j * Z j = 1) (j : Option V) :
    roundedEval Z (relator D L (.inl (.inl j))) = 1 := by
  cases j with
  | none =>
    change roundedEval Z (marker * marker : F V) = 1
    simp
  | some j =>
    change roundedEval Z (gen j * gen j) = 1
    simp [hSq]

theorem roundedEval_central (j : V) :
    roundedEval Z (relator D L (.inl (.inr j))) = 1 := by
  change roundedEval Z (marker * gen j * marker⁻¹ * (gen j)⁻¹) = 1
  simp [mul_assoc]

def rowError (x : X) : ℝ :=
  ∑ r, hsDistance (rowRelator Z (rowName D L x) (D.rhs x) r) 1 ^ 2

theorem rowError_nonneg (x : X) : 0 ≤ rowError D L Z x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

variable [Fintype X]

set_option maxHeartbeats 180000 in
theorem certificate_error (hSq : ∀ j, Z j * Z j = 1)
    (K : ℕ) (C : List (Letter (F V) (Relator V X))) (hK : C.length ≤ K)
    (w : F V) (hw : BaseNormalClosureCertificate.eval (relator D L) C = w) :
    hsDistance (roundedEval Z w) 1 ^ 2 ≤ (K : ℝ) ^ 2 * ∑ x, rowError D L Z x := by
  let E : ℝ := ∑ x, rowError D L Z x
  have hE : 0 ≤ E := Finset.sum_nonneg fun x _ => rowError_nonneg D L Z x
  have hOne : hsDistance (1 : U d) 1 ^ 2 = 0 := by
    simp only [hsDistance, sub_self, norm_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
  have hbound (i : Relator V X) : hsDistance (roundedEval Z (relator D L i)) 1 ^ 2 ≤ E := by
    rcases i with (j | j) | ⟨x, r⟩
    · rw [roundedEval_square D L Z hSq, hOne]
      exact hE
    · rw [roundedEval_central D L Z, hOne]
      exact hE
    · rw [roundedEval_row]
      have hr : hsDistance (rowRelator Z (rowName D L x) (D.rhs x) r) 1 ^ 2 ≤
          rowError D L Z x :=
        Finset.single_le_sum
          (f := fun k => hsDistance (rowRelator Z (rowName D L x) (D.rhs x) k) 1 ^ 2)
          (fun _ _ => sq_nonneg _) (mem_univ r)
      exact hr.trans (Finset.single_le_sum (f := rowError D L Z)
        (fun y _ => rowError_nonneg D L Z y) (mem_univ x))
  exact squared_certificate_bound (roundedEval Z) (relator D L) C w hw K hK E hE hbound

end
end HaltingLCS.LocalCertificates
