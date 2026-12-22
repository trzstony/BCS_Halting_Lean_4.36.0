module

public import Papers.LowTotalDegree.GridDyadicRobustness
import Mathlib.Tactic

/-! Reed–Solomon on any finite evaluation subset, with the dyadic
estimate transferred back down to the actual unpadded grid. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Finset Function
open scoped BigOperators

variable {A K : Type} [Fintype A] [Nonempty A] [Field K] [Fintype K]

omit [Field K] [Fintype K] [Nonempty A] in
theorem axis_mean_nonneg {D : Type} [Fintype D] [DecidableEq D]
    (code : Finset (A → K)) (hc : code.Nonempty) (f : (D → A) → K) :
    0 ≤ (𝔼 i : D, axisLossAt code hc f i) := by
  unfold axisLossAt localCodeDistance distance
  exact expect_nonneg fun i _ => expect_nonneg fun x _ =>
    Finset.le_inf' _ _ fun g _ => expect_nonneg fun a _ => mismatch_nonneg _ _

omit [Fintype K] in
theorem uniform_robustness_one (C : Submodule K (A → K)) (code : Finset (A → K))
    (hc : code.Nonempty) (heq : ∀ g, g ∈ code ↔ g ∈ C) :
    UniformRobustness C code hc (Fin 1) 1 := by
  intro f
  let E : (Fin 1 → A) ≃ A :=
    { toFun := fun x => x 0
      invFun := fun a _ => a
      left_inv := fun x => by
        funext i
        have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
        change x 0 = x i
        rw [hi]
      right_inv := fun _ => rfl }
  let g := f ∘ E.symm
  obtain ⟨p, hp, hh⟩ := exists_mem_eq_inf' hc (distance g)
  refine ⟨p ∘ E, ?_, ?_⟩
  · intro i x
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simpa only [Function.comp_apply, E, Equiv.coe_fn_mk, update_self] using (heq p).mp hp
  have hdist : distance f (p ∘ E) = distance g p :=
    Fintype.expect_equiv E _ _ fun x => by simp [g]
  rw [one_mul, hdist, ← hh]
  apply le_of_eq
  symm
  trans (𝔼 i : Fin 1, localCodeDistance code hc g)
  · refine expect_congr rfl fun i _ => ?_
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    unfold axisLossAt
    rw [← Fintype.expect_const (ι := Fin 1 → A) (localCodeDistance code hc g)]
    apply expect_congr rfl
    intro x _
    apply congrArg (localCodeDistance code hc)
    funext a
    apply congrArg f
    funext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact update_self 0 a x
  · exact Fintype.expect_const _

omit [Fintype K] in
theorem uniform_robustness_padding_fin
    (C : Submodule K (A → K)) (code : Finset (A → K)) (hc : code.Nonempty)
    (hConst : ∀ a, (fun _ => a) ∈ code)
    {m k : ℕ} (hm : 0 < m) (hmk : m ≤ k)
    (R : ℝ) (hR : 0 ≤ R) (h : UniformRobustness C code hc (Fin k) R) :
    UniformRobustness C code hc (Fin m) R := by
  let : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  let e : Fin m ⊕ Fin (k - m) ≃ Fin k :=
    Fintype.equivOfCardEq (by simp [Nat.add_sub_of_le hmk])
  have he := (uniform_robustness_reindex e C code hc R).mpr h
  have hp := uniform_robustness_padding C code hc hConst R he
  intro f
  obtain ⟨v, hv, hd⟩ := hp f
  refine ⟨v, hv, hd.trans (mul_le_mul_of_nonneg_right ?_ ?_)⟩
  · apply mul_le_of_le_one_right hR
    simp only [Fintype.card_fin]
    have hn : (0 : ℝ) ≤ ((k - m : ℕ) : ℝ) := Nat.cast_nonneg _
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  · exact axis_mean_nonneg code hc f

set_option linter.unusedFintypeInType false in
-- The proof takes minima over finite sets of words.
omit [Nonempty A] [Fintype A] in
theorem grid_rs_robust_uniform (J : Finset K) (hJ : J.Nonempty) (r m : ℕ)
    (hm : 0 < m) (hr : 64 * m * r ≤ J.card)
    (code : Finset (J → K)) (hc : code.Nonempty)
    (heq : ∀ g, g ∈ code ↔ g ∈ Cslib.Code.reedSolomon Subtype.val (r + 1)) :
    UniformRobustness (Cslib.Code.reedSolomon Subtype.val (r + 1))
      code hc (Fin m) (32 * (m : ℝ) ^ 8) := by
  classical
  let : Nonempty J := hJ.to_subtype
  let C := Cslib.Code.reedSolomon (Subtype.val : J → K) (r + 1)
  have hConst (a : K) : (fun _ : J => a) ∈ C := by
    apply Cslib.Code.mem_reedSolomon.mpr
    refine ⟨Polynomial.C a, ?_, funext fun _ => Polynomial.eval_C⟩
    exact (Polynomial.degree_C_le).trans_lt (by exact_mod_cast Nat.zero_lt_succ r)
  by_cases h : m = 1
  · subst m
    intro f
    obtain ⟨w, hw, hf⟩ := uniform_robustness_one C code hc heq f
    refine ⟨w, hw, hf.trans (mul_le_mul_of_nonneg_right (by norm_num) ?_)⟩
    exact axis_mean_nonneg code hc f
  · have h₂ : 1 < m := by omega
    have h₁₂ : 128 * r ≤ J.card := (by nlinarith : 128 * r ≤ 64 * m * r).trans hr
    have hBase : UniformRobustness C code hc (Fin 2) 32 := by
      intro f
      obtain ⟨v, hv, hd⟩ := grid_rs_robust_two J hJ r h₁₂ code hc heq f
      refine ⟨v, fun i x => (heq _).mp (hv i x), ?_⟩
      have hSymm : distance f v = distance v f := by
        apply expect_congr rfl
        intro x _
        by_cases hx : f x = v x
        · simp [hx]
        · rw [mismatch_of_ne hx, mismatch_of_ne (Ne.symm hx)]
      exact hSymm.symm ▸ hd
    let α := (r : ℝ) / J.card
    have hα : 0 ≤ α := by positivity
    have hn : 0 < (J.card : ℝ) := by exact_mod_cast hJ.card_pos
    have hSmall : 64 * (m : ℝ) * α ≤ 1 := by
      dsimp only [α]
      rw [← mul_div_assoc, div_le_one₀ hn]
      exact_mod_cast hr
    have hDist (f : J → K) (hf : f ∈ C) (g : J → K) (hg : g ∈ C) (hne : f ≠ g) :
        1 - α ≤ distance f g := by
      have ha := grid_rs_agreement_card (Subtype.val : J → K) Subtype.val_injective r
        (⟨f,hf⟩ : C) (⟨g,hg⟩ : C) (fun h => hne (congrArg Subtype.val h))
      have hb := card_filter_add_card_filter_not (s := (univ : Finset J))
        (p := fun x => f x = g x)
      rw [card_univ, Fintype.card_coe] at hb
      dsimp only [α]
      rw [distance_count, Fintype.card_coe, le_div_iff₀ hn]
      have ha' : ((univ.filter fun x : J => f x = g x).card : ℝ) ≤ r := by exact_mod_cast ha
      have hb' : ((univ.filter fun x : J => f x = g x).card : ℝ) +
          ((univ.filter fun x : J => f x ≠ g x).card : ℝ) = J.card := by exact_mod_cast hb
      calc
        _ = (J.card : ℝ) - r := by field_simp
        _ ≤ _ := by linarith
    let t := Nat.clog 2 m - 1
    have ht : t + 1 = Nat.clog 2 m := by
      have := Nat.clog_pos (by decide : 1 < 2) h₂
      omega
    have hk := dyadic_padding m h₂
    rw [← ht] at hk
    have hh := dyadic_uniform_robustness C hConst code hc m hm α hα hSmall hDist hBase t hk.2
    have hp := uniform_robustness_padding_fin C code hc (fun a => (heq _).mpr (hConst a))
      hm hk.1 _ (by positivity) hh
    intro f
    obtain ⟨v, hv, hd⟩ := hp f
    refine ⟨v, hv, hd.trans (mul_le_mul_of_nonneg_right ?_ ?_)⟩
    · exact_mod_cast dyadic_recurrence_bound m h₂
    · exact axis_mean_nonneg code hc f

end Papers.LowTotalDegree.Grid
