module

public import Papers.LowTotalDegree.AffineSpaces
import Mathlib.Tactic

/-! Affine coordinate changes preserve total degree and specialize the root bound. -/

@[expose] public section

namespace Papers.LowTotalDegree.AffineSpaces

open Finset EndToEnd MvPolynomial Function

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {k m d : ℕ}

local notation "V" j => (Fin j → F)

lemma sum_coordinate (z : (V k)) : (∑ j : Fin k, z j • Pi.single j (1 : F)) = z := by
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  rw [sum_eq_single i]
  · simp
  · intro j _ hj; simp [Ne.symm hj]
  · simp

/-- The affine-linear expression of an ambient coordinate on an affine chart. -/
noncomputable def coordinate (a : (V m)) (L : (V k) →ₗ[F] (V m)) (i : Fin m) :
    MvPolynomial (Fin k) F :=
  C (a i) + ∑ j : Fin k, C (L (Pi.single j 1) i) * X j

lemma coordinate_eval (a : (V m)) (L : (V k) →ₗ[F] (V m)) (z : (V k)) (i : Fin m) :
    eval z (coordinate a L i) = (a + L z) i := by
  unfold coordinate
  simp only [map_add, map_sum, map_mul, eval_C, eval_X, Pi.add_apply]
  congr 1
  conv_rhs => rw [← sum_coordinate z, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

lemma coordinate_degree (a : (V m)) (L : (V k) →ₗ[F] (V m)) (i : Fin m) :
    (coordinate a L i).totalDegree ≤ 1 := by
  unfold coordinate
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · rw [totalDegree_C]; omega
  · refine MvPolynomial.totalDegree_finsetSum_le fun j _ => ?_
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X, zero_add])

/-- A polynomial restricted along a chart, without assuming its linear part injective. -/
noncomputable def restrict (a : (V m)) (L : (V k) →ₗ[F] (V m)) (P : MvPolynomial (Fin m) F) :
    MvPolynomial (Fin k) F := aeval (coordinate a L) P

lemma restrict_eval (a : (V m)) (L : (V k) →ₗ[F] (V m)) (P : MvPolynomial (Fin m) F)
    (z : (V k)) : eval z (restrict a L P) = eval (a + L z) P := by
  unfold restrict
  induction P using MvPolynomial.induction_on with
  | C b => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X, eval_X, coordinate_eval]

lemma restrict_degree (a : (V m)) (L : (V k) →ₗ[F] (V m)) (P : MvPolynomial (Fin m) F) :
    (restrict a L P).totalDegree ≤ P.totalDegree := by
  unfold restrict
  rw [aeval_def, eval₂_eq']
  refine totalDegree_finsetSum_le (fun s hs => ?_)
  rw [algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    _ ≤ ∑ j, s j := sum_le_sum fun j _ =>
      (totalDegree_pow _ _).trans
        (by simpa using Nat.mul_le_mul_left (s j) (coordinate_degree a L j))
    _ = s.sum fun _ e => e := by rw [Finsupp.sum_fintype]; simp
    _ ≤ P.totalDegree := le_totalDegree hs

/-- Restriction of a global degree-bounded function is represented in affine coordinates. -/
lemma legal_restrict_flat {a : (V m)} {L : (V k) →ₗ[F] (V m)} {g : (V m) → F}
    (hg : Legal (EndToEnd.code F m d) (flat a L) g) :
    ∃ P : MvPolynomial (Fin k) F, P.totalDegree ≤ d ∧ ∀ z, g (a + L z) = eval z P := by
  classical
  obtain ⟨w, hw, hgw⟩ := hg
  simp only [EndToEnd.code, mem_filter, mem_univ, true_and] at hw
  obtain ⟨P, hP, hwP⟩ := hw
  exact ⟨restrict a L P, (restrict_degree a L P).trans hP, fun z => by
    rw [hgw _ (mem_flat.mpr ⟨z, rfl⟩), hwP, restrict_eval]⟩

/-- A polynomial on the flat extends without increasing total degree, using a linear
left inverse of its injective chart. -/
lemma extend_flat {a : (V m)} {L : (V k) →ₗ[F] (V m)} (hL : Injective L)
    (P : MvPolynomial (Fin k) F) :
    ∃ Q : MvPolynomial (Fin m) F, Q.totalDegree ≤ P.totalDegree ∧
      ∀ z, eval (a + L z) Q = eval z P := by
  obtain ⟨B, hB⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hL)
  refine ⟨restrict (-B a) B P, restrict_degree _ _ _, fun z => ?_⟩
  have hz : B (L z) = z := DFunLike.congr_fun hB z
  rw [restrict_eval, map_add, hz, ← add_assoc, neg_add_cancel, zero_add]

/-- The paper's legal answers in k coordinates are exactly restrictions of the ambient code. -/
theorem legal_iff_flat_poly {a : (V m)} {L : (V k) →ₗ[F] (V m)} (hL : Injective L)
    (g : (V m) → F) : Legal (EndToEnd.code F m d) (flat a L) g ↔
      ∃ P : MvPolynomial (Fin k) F, P.totalDegree ≤ d ∧ ∀ z, g (a + L z) = eval z P := by
  classical
  refine ⟨legal_restrict_flat, fun ⟨P, hP, hg⟩ => ?_⟩
  obtain ⟨Q, hQ, hPQ⟩ := extend_flat (a := a) hL P
  refine ⟨fun x => eval x Q, ?_, ?_⟩
  · simp only [EndToEnd.code, mem_filter, mem_univ, true_and]
    exact ⟨Q, hQ.trans hP, fun _ => rfl⟩
  · intro x hx
    obtain ⟨z, rfl⟩ := mem_flat.mp hx
    exact (hg z).trans (hPQ z).symm

/-- Local agreement on a k-flat is no greater than d times q to the power k-1. -/
theorem flat_agree_le {a : (V m)} {L : (Fin (k + 1) → F) →ₗ[F] (V m)} (hL : Injective L)
    {g h : (V m) → F} (hg : Legal (EndToEnd.code F m d) (flat a L) g)
    (hh : Legal (EndToEnd.code F m d) (flat a L) h) (hne : ∃ x ∈ flat a L, g x ≠ h x) :
    ((flat a L).filter fun x => g x = h x).card ≤ d * Fintype.card F ^ k := by
  obtain ⟨P, hP, hPg⟩ := legal_restrict_flat hg
  obtain ⟨Q, hQ, hQh⟩ := legal_restrict_flat hh
  have hPQ : P - Q ≠ 0 := by
    obtain ⟨x, hx, hgh⟩ := hne
    obtain ⟨z, rfl⟩ := mem_flat.mp hx
    intro h
    exact hgh (by rw [hPg, hQh, sub_eq_zero.mp h])
  have himg : ((flat a L).filter fun x => g x = h x) =
      (univ.filter fun z => eval z (P - Q) = 0).image (fun z => a + L z) := by
    ext x
    simp only [mem_filter, mem_image, mem_univ, true_and, mem_flat]
    constructor
    · rintro ⟨⟨z, rfl⟩, hx⟩
      exact ⟨z, by rw [map_sub, ← hPg, ← hQh, sub_eq_zero.mpr hx], rfl⟩
    · rintro ⟨z, hx, rfl⟩
      exact ⟨⟨z, rfl⟩, by rw [hPg, hQh]; simpa only [map_sub, sub_eq_zero] using hx⟩
  rw [himg, card_image_of_injective _ (flat_inj hL)]
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hp := root_fraction_le hPQ
  have hd : ((P - Q).totalDegree : ℝ) ≤ d := by
    exact_mod_cast ((totalDegree_sub _ _).trans (max_le hP hQ))
  have hu := hp.trans (div_le_div_of_nonneg_right hd hq.le)
  rw [pow_succ, div_mul_eq_div_div, div_le_div_iff_of_pos_right hq,
    div_le_iff₀ (pow_pos hq k)] at hu
  exact_mod_cast hu

/-- The affine-flat agreement estimate never requires a worse parameter than the line test. -/
theorem flat_agree_chiLine {a : (V m)} {L : (Fin (k + 1) → F) →ₗ[F] (V m)} (hL : Injective L)
    {g h : (V m) → F} (hg : Legal (EndToEnd.code F m d) (flat a L) g)
    (hh : Legal (EndToEnd.code F m d) (flat a L) h) (hne : ∃ x ∈ flat a L, g x ≠ h x) :
    (((flat a L).filter fun x => g x = h x).card : ℝ) ≤
      chiLine F d * ((flat a L).card - 1 : ℝ) := by
  have hp := flat_agree_le hL hg hh hne
  have hq : (2 : ℝ) ≤ Fintype.card F := by exact_mod_cast two_le_card_F (F := F)
  have hqk : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ k := one_le_pow₀ (by linarith)
  have hq' : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := by linarith
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  rw [card_flat hL, Nat.cast_pow, chiLine, div_mul_eq_mul_div, le_div_iff₀ hq']
  calc
    _ ≤ ((d : ℝ) * (Fintype.card F : ℝ) ^ k) * ((Fintype.card F : ℝ) - 1) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hp) hq'.le
    _ ≤ _ := by rw [pow_succ]; nlinarith [mul_le_mul_of_nonneg_left hqk hd]

end Papers.LowTotalDegree.AffineSpaces
