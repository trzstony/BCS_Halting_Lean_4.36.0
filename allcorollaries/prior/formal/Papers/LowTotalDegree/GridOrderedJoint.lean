module

public import Papers.LowTotalDegree.GridHiddenAverages
public import Papers.LowTotalDegree.GridFineSlotLaw
import Mathlib.Tactic

/-! Average the actual fine-law conditional remainder on the independent
grid pair and the verifier's true hidden-slot distribution. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Finset
open scoped BigOperators

variable {Q H I A : Type} [Fintype Q] [Fintype H] [Fintype I] [Fintype A]

def hiddenLabel (f g : Q × Q → H → A) (t : HiddenPair Q) : H → A :=
  if t.1 then g t.2 else f t.2

open scoped Classical in
noncomputable def fineError (μ : H → ℝ) (f : H → A) (a : A) : ℝ :=
  ∑ j, if f j ≠ a then μ j else 0

omit [Fintype Q] [Fintype I] [Fintype A] in
open scoped Classical in
theorem grid_fineError_bounds (μ : H → ℝ) (hμ : ∀ j, 0 ≤ μ j) (hμ₁ : ∑ j, μ j = 1)
    (f : H → A) (a : A) :
    0 ≤ fineError μ f a ∧ fineError μ f a ≤ 1 := by
  refine ⟨sum_nonneg fun j _ => ite_nonneg (hμ j) le_rfl, ?_⟩
  rw [← hμ₁]
  refine sum_le_sum fun j _ => ?_
  by_cases h : f j ≠ a
  · simp [h]
  · simp [h, hμ j]

omit [Fintype Q] [Fintype I] [Fintype A] in
open scoped Classical in
theorem grid_fineError_complement (μ : H → ℝ) (hμ₁ : ∑ j, μ j = 1)
    (f : H → A) (a : A) :
    fineError μ f a = 1 - ∑ j, if f j = a then μ j else 0 := by
  unfold fineError
  rw [← hμ₁, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by_cases (fun h : f j = a => by simp [h]) (fun h => by simp [h])

open scoped Classical in
/-- The manuscript's probabilistic estimate before its numerical RMS
simplification. Point independence is used only for the baseline product,
not for competing outcomes within one ordered question. -/
theorem grid_ordered_joint_remainder
    (p : Q → ℝ) (hp : ∀ q, 0 ≤ p q) (hp₁ : ∑ q, p q = 1)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (table : I → Q → A)
    (μ : Q × Q → I → H → ℝ) (hμ : ∀ q i j, 0 ≤ μ q i j)
    (hμ₁ : ∀ q i, ∑ j, μ q i j = 1)
    (f g : Q × Q → H → A)
    (base : I → Q → A → ℝ) (hbase : ∀ i q a, 0 ≤ base i q a)
    (hbase1 : ∀ i q, ∑ a, base i q a = 1)
    (hmode : ∀ i q a, base i q a ≤ base i q (table i q))
    (hcost : ∀ i, (∑ q, p q * (1 - base i q (table i q))) ≤ 1 / 8)
    (lam : HiddenPair Q × I → ℝ) (hlam : ∀ t, 0 ≤ lam t)
    (hdev : ∀ t a,
      |(∑ j, if hiddenLabel f g t.1 j = a then μ t.1.2 t.2 j else 0) -
        base t.2 (hiddenTested t.1) a| ≤ lam t)
    {θ : ℝ} (hθ : √(∑ t, hiddenColumnWeight p w t * (lam t) ^ 2) ≤ θ) :
    let W := hiddenColumnWeight p w
    let qz (t : HiddenPair Q × I) :=
      fineError (μ t.1.2 t.2) (hiddenLabel f g t.1) (table t.2 (hiddenTested t.1))
    let sp := ∑ t, W t * qz t
    let s := ∑ i, w i * ∑ q, p q * (1 - base i q (table i q))
    let J := ∑ t : HiddenPair Q × I, W t * ∑ j, if
      f t.1.2 j ≠ table t.2 t.1.2.1 ∧ g t.1.2 j ≠ table t.2 t.1.2.2 then μ t.1.2 t.2 j else 0
    let L := ∑ t : HiddenPair Q × I, W t * ∑ j, ∑ k, if
      (f t.1.2 j = f t.1.2 k) ≠ (g t.1.2 j = g t.1.2 k) then
      μ t.1.2 t.2 j * μ t.1.2 t.2 k else 0
    sp - J ≤ sp / 2 + θ * (2 * √sp + √s) + s / 8 + L := by
  let W := hiddenColumnWeight p w
  let qz (t : HiddenPair Q × I) :=
    fineError (μ t.1.2 t.2) (hiddenLabel f g t.1) (table t.2 (hiddenTested t.1))
  let qx (t : HiddenPair Q × I) := qz (flipHiddenSlot t.1, t.2)
  let d (i : I) (q : Q) := 1 - base i q (table i q)
  let z₀ (t : HiddenPair Q × I) := d t.2 (hiddenTested t.1)
  let x₀ (t : HiddenPair Q × I) := z₀ (flipHiddenSlot t.1, t.2)
  let s := ∑ i, w i * ∑ q, p q * d i q
  let sp := ∑ t, W t * qz t
  let J (t : HiddenPair Q × I) := ∑ j, if
    f t.1.2 j ≠ table t.2 t.1.2.1 ∧ g t.1.2 j ≠ table t.2 t.1.2.2 then μ t.1.2 t.2 j else 0
  let L (t : HiddenPair Q × I) := ∑ j, ∑ k, if
    (f t.1.2 j = f t.1.2 k) ≠ (g t.1.2 j = g t.1.2 k) then
    μ t.1.2 t.2 j * μ t.1.2 t.2 k else 0
  have hW (t : HiddenPair Q × I) : 0 ≤ W t :=
    mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (hp _) (hp _))) (hw _)
  have hz (t : HiddenPair Q × I) : 0 ≤ qz t ∧ qz t ≤ 1 :=
    grid_fineError_bounds _ (hμ _ _) (hμ₁ _ _) _ _
  have hx (t : HiddenPair Q × I) : 0 ≤ qx t ∧ qx t ≤ 1 := hz _
  have hd (i : I) (q : Q) : 0 ≤ d i q ∧ d i q ≤ 1 := by
    have h := single_le_sum (fun j (_ : j ∈ (univ : Finset A)) => hbase i q j)
      (mem_univ (table i q))
    rw [hbase1] at h
    exact ⟨sub_nonneg.mpr h, sub_le_self _ (hbase _ _ _)⟩
  have hdz (t : HiddenPair Q × I) : 0 ≤ z₀ t ∧ z₀ t ≤ 1 := hd _ _
  have hspX : ∑ t, W t * qx t = sp :=
    grid_hidden_flip_average p w (fun t i => qz (t, i))
  have hs : ∑ t, W t * z₀ t = s := grid_hidden_point_average p hp₁ w d
  have hq (t : HiddenPair Q × I) : |qz t - z₀ t| ≤ lam t := by
    have hh := hdev t (table t.2 (hiddenTested t.1))
    simp only [qz, z₀, d, grid_fineError_complement _ (hμ₁ _ _)]
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    exact hh
  have hΔz : √(∑ t, W t * (qz t - z₀ t) ^ 2) ≤ θ := by
    apply le_trans (Real.sqrt_le_sqrt ?_) hθ
    refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (hW t)
    rw [← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (hlam t)).mpr (hq t)
  have hΔx : √(∑ t, W t * (qx t - x₀ t) ^ 2) ≤ θ := by
    have hh := grid_hidden_flip_average p w (fun t i => (qz (t, i) - z₀ (t, i)) ^ 2)
    rw [hh]
    exact hΔz
  have hprod : ∑ t, W t * (x₀ t * z₀ t) ≤ s / 8 := by
    have hh : ∑ t, W t * (x₀ t * z₀ t) =
        ∑ i, w i * ∑ x, ∑ z, (p x * p z) * (d i x * d i z) := by
      have he (t : HiddenPair Q) : hiddenTested (flipHiddenSlot t) = hiddenOther t := by
        obtain ⟨b, q⟩ := t
        cases b <;> rfl
      simpa only [x₀, z₀, he] using grid_hidden_base_product p w d
    rw [hh]
    exact grid_base_error_product p w hw d
      (fun i => sum_nonneg fun q _ => mul_nonneg (hp q) (hd i q).1) hcost
  have hpt (t : HiddenPair Q × I) :
      qz t - J t ≤ qz t / 2 + |lam t| * qz t + qz t * qx t + L t := by
    let gz := hiddenLabel f g t.1
    let gx := hiddenLabel f g (flipHiddenSlot t.1)
    let a := table t.2 (hiddenTested (flipHiddenSlot t.1))
    let b := table t.2 (hiddenTested t.1)
    have hmode' c (hc : c ≠ b) :
        (∑ j, if gz j = c then μ t.1.2 t.2 j else 0) ≤ 1 / 2 + lam t :=
      grid_nonmode_mass (base t.2 (hiddenTested t.1))
        (fun a => ∑ j, if gz j = a then μ t.1.2 t.2 j else 0)
        (hbase _ _) (hbase1 _ _) b (hmode _ _) (hdev t) c hc
    have hh := grid_pair_remainder_pointwise (μ t.1.2 t.2) (hμ _ _) (hμ₁ _ _)
      gx gz a b (hlam t) hmode'
    simp only [abs_of_nonneg (hlam t)]
    obtain ⟨⟨bit, q⟩, i⟩ := t
    cases bit
    · simpa [gx, gz, a, b, qz, qx, J, L, fineError, hiddenLabel, hiddenTested, flipHiddenSlot,
        and_comm, iff_comm] using hh
    · simpa [gx, gz, a, b, qz, qx, J, L, fineError, hiddenLabel, hiddenTested, flipHiddenSlot,
        ne_comm, and_comm, iff_comm] using hh
  exact grid_average_joint_remainder W qx qz x₀ z₀ J L lam hW hx hz hdz hspX rfl hs
    hθ hΔx hΔz hprod hpt

end Papers.LowTotalDegree.Grid
