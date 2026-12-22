module

public import Papers.LowTotalDegree.TracialSignDecoding
public import Papers.LowTotalDegree.JointMainFinite
import Mathlib.Tactic

/-!
# The tracial first estimate

The finite joint-measurement theorem supplies the table POVM with its stated correlation
deficit. The deterministic classical decoding hypothesis is the source's `eq:classical`,
on the chosen finite alphabets of local and global words.
-/

@[expose] public section

namespace Papers.LowTotalDegree.TracialFirstEstimate

open Matrix Finset Real TracialSpectral TracialSignDecoding
open scoped MatrixOrder ComplexOrder

variable {n X C G P T : Type*} [Fintype n] [DecidableEq n] [Fintype X] [DecidableEq X]
  [Fintype T] [Fintype C] [DecidableEq C] [Fintype G] [Fintype P]

/-- A single signed query retains the block, the point, and the independently sampled sign. -/
abbrev SignedQuery (X T : Type*) := Finset X × X × T

noncomputable def queryWeight (μ : Finset X → ℝ) (ρ : T → ℝ) (j : SignedQuery X T) : ℝ :=
  μ j.1 * ((if j.2.1 ∈ j.1 then (1 : ℝ) else 0) / j.1.card) * ρ j.2.2

omit [Fintype T] in
lemma queryWeight_nonneg {μ : Finset X → ℝ} (hμ : IsPairLaw μ) (ρ : T → ℝ)
    (hρ : ∀ σ, 0 ≤ ρ σ) (j : SignedQuery X T) : 0 ≤ queryWeight μ ρ j := by
  unfold queryWeight
  positivity [hμ.nonneg j.1, hρ j.2.2]

lemma queryWeight_nested (μ : Finset X → ℝ) (ρ : T → ℝ) (f : SignedQuery X T → ℝ) :
    ∑ j, queryWeight μ ρ j * f j =
      ∑ S : Finset X, μ S * ∑ x ∈ S, (1 / (S.card : ℝ)) * ∑ σ, ρ σ * f (S, x, σ) := by
  simp only [Fintype.sum_prod_type, queryWeight]
  refine sum_congr rfl fun S _ => ?_
  rw [← sum_subset (subset_univ S) (fun x _ hx => by simp [hx]), Finset.mul_sum]
  refine sum_congr rfl fun x hx => ?_
  simp only [hx, ite_true, Finset.mul_sum]
  exact sum_congr rfl fun σ _ => by ring

lemma queryWeight_marginal {μ : Finset X → ℝ} (hμ : IsPairLaw μ) (ρ : T → ℝ)
    (f : X × T → ℝ) : ∑ j, queryWeight μ ρ j * f j.2 =
      ∑ i, signQueryWeight ρ i * f i := by
  simp only [Fintype.sum_prod_type, queryWeight, signQueryWeight]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [← sum_mul, ← sum_mul, hμ.marginal_eq]
  ring

variable [Nonempty n] [Nonempty G] [Nonempty C]

/-- Tracial Proposition 4.2. The joint-measurement theorem is applied to the
Naimark-dilation bounds, and all transformations to the word POVM are explicit. -/
theorem tracial_first_estimate {μ : Finset X → ℝ} (hμ : IsPairLaw μ)
    (ρ : T → ℝ) (hρ : ∀ σ, 0 ≤ ρ σ) (hρ1 : ∑ σ, ρ σ = 1)
    (H : X × T → Matrix n n ℂ) (hH : ∀ i, (H i).IsHermitian) (hH2 : ∀ i, H i * H i = 1)
    (A : Finset X → G → Matrix n n ℂ) (hA : ∀ S, Comparison.IsPOVM (A S))
    (tag : Finset X → G → X → C) (sign : C → T → Bool) (ev : P → X → C)
    (hortho : ∀ c c', ∑ σ, ρ σ * (signed (sign c σ) * signed (sign c' σ)) =
      if c = c' then 1 else 0)
    {χ e R : ℝ} (hχ : 0 ≤ χ) (hχ1 : χ ≤ 1 / 2) (he : 0 ≤ e) (he1 : e ≤ 1) (hR : 0 ≤ R)
    (hag : ∀ S, μ S ≠ 0 → ∀ g h, (∃ x ∈ S, tag S g x ≠ tag S h x) →
      ((S.filter fun x => tag S g x = tag S h x).card : ℝ) ≤ χ * ((S.card : ℝ) - 1))
    (hloss : ∑ S : Finset X, μ S * ∑ x ∈ S, (1 / (S.card : ℝ)) * ∑ σ, ρ σ *
      signDisagreement (A S) (tag S) (fun σ c => signed (sign c σ)) H x σ ≤ e)
    (hClass : ∀ (g : Finset X → G) (a : X → C),
      ∃ P₀, wordDist univ (ev P₀) a ≤ R * ∑ S, μ S * wordDist S a (tag S (g S))) :
    ∃ F : P → Matrix n n ℂ, Comparison.IsPOVM F ∧
      tracialWordLoss μ A tag F ev / Fintype.card n ≤ 2 ^ 26 * (1 + R) * e ^ (1 / 8 : ℝ) := by
  classical
  let B := blockSetup hμ ρ hρ hρ1 H hH hH2
  have hsq (σ : T) (c : C) : signed (sign c σ) * signed (sign c σ) = 1 := by
    cases sign c σ <;> norm_num [signed]
  have hRob := rob_of_block_POVM hμ ρ hρ hρ1 H hH hH2 A hA tag
    (fun σ c => signed (sign c σ)) hsq hortho hχ hχ1 he hag hloss
  obtain ⟨J, hJ, _, hb⟩ := B.main_finite (by norm_num : (1 : ℝ) ≤ 4) hRob
  have hvEq : B.value J = jointCorrelation B (fun i t => t i) J := by
    rw [B.value_eq, Finset.sum_comm]
    unfold jointCorrelation Joint.Setup.tauR
    simp only [Finset.mul_sum, Finset.sum_div, signed, Joint.sgn]
    exact sum_congr rfl fun i _ => sum_congr rfl fun t _ => by
      rw [trace_mul_comm (J t)]
      ring
  rw [hvEq] at hb
  have hJ' : Comparison.IsPOVM J := hJ
  let q := queryWeight μ ρ
  let u (j : SignedQuery X T) := Merge.group
    (fun r g => sign (tag r.1 g r.2.1) r.2.2) (A j.1) j
  let v (j : SignedQuery X T) := B.Pj j.2
  let w (j : SignedQuery X T) := Merge.group (fun i t => t i) J j.2
  have hu (j : SignedQuery X T) : Comparison.IsPOVM (u j) := Merge.group_isPOVM _ (hA j.1) _
  have hv (j : SignedQuery X T) : Comparison.IsPOVM (v j) := ⟨B.Pj_psd _, B.sum_Pj _⟩
  have hw (j : SignedQuery X T) : Comparison.IsPOVM (w j) := Merge.group_isPOVM _ hJ' _
  let D : ℝ := Fintype.card n
  have hD : 0 < D := Nat.cast_pos.mpr Fintype.card_pos
  have hpt (j : SignedQuery X T) : Comparison.dsq (1 : Matrix n n ℂ) (u j) (v j) / D =
      signDisagreement (A j.1) (tag j.1) (fun σ c => signed (sign c σ)) H j.2.1 j.2.2 := by
    rw [tracial_dsq_bits (hu j) (hv j)]
    dsimp only [u, v]
    rw [bitObservable_group, bitObservable_Pj]
    rfl
  have h₁ : ∑ j, q j * (Comparison.dsq (1 : Matrix n n ℂ) (u j) (v j) / D) ≤ e := by
    simp only [hpt, q]
    rw [queryWeight_nested]
    exact hloss
  let b : ℝ := 2 ^ 20 * √((64 * e) ^ (1 / 4 : ℝ) + 16 * √e)
  have h₂ : ∑ j, q j * (Comparison.dsq (1 : Matrix n n ℂ) (v j) (w j) / D) ≤ b / 2 := by
    have hh := queryWeight_marginal hμ ρ (fun i => Comparison.dsq (1 : Matrix n n ℂ)
      (B.Pj i) (Merge.group (fun i t => t i) J i) / D)
    change ∑ j, q j * (Comparison.dsq (1 : Matrix n n ℂ) (v j) (w j) / D) =
      ∑ i, B.ν i * (Comparison.dsq (1 : Matrix n n ℂ) (B.Pj i)
        (Merge.group (fun i t => t i) J i) / D) at hh
    rw [hh, joint_dsq_eq_deficit B (fun i t => t i) hJ']
    linarith
  let s : ℝ := (∑ j, q j * Comparison.dsq (1 : Matrix n n ℂ) (u j) (w j)) / D
  have hs : s ≤ 2 * e + 2 ^ 23 * e ^ (1 / 8 : ℝ) := by
    have hbn := Tensor.first_deficit_le he he1
    have hb' : b ≤ 2 ^ 23 * e ^ (1 / 8 : ℝ) := by
      simpa only [b, show (2 : ℝ) ^ 16 * 4 ^ 2 = 2 ^ 20 by norm_num] using hbn
    apply le_trans ?_ (add_le_add_right hb' _)
    simp only [← mul_div_assoc, ← Finset.sum_div] at h₁ h₂
    have h₁' := (div_le_iff₀ hD).mp h₁
    have h₂' := (div_le_iff₀ hD).mp h₂
    unfold s
    apply (div_le_iff₀ hD).mpr
    have ht := averaged_sign_transfer (show (1 : Matrix n n ℂ).PosSemidef from PosSemidef.one)
      q (queryWeight_nonneg hμ ρ hρ) u v w hu hv hw h₁' (b := b * D) (by linarith)
    linarith
  obtain ⟨decode, hdecode⟩ := exists_symbol_readout ρ hρ hρ1 sign hortho
    (fun (j : Finset X × X) => A j.1) (fun j => hA j.1) J hJ'
    (fun j g => tag j.1 g j.2) Prod.snd (fun x t σ => t (x, σ))
  let f (t : (X × T) → Bool) (x : X) := decode x t
  have hraw : tracialWordLoss μ A tag J f / D ≤ 4 * s := by
    dsimp only [s]
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hD.le
    have hnest := queryWeight_nested μ ρ (fun j =>
      Comparison.dsq (1 : Matrix n n ℂ) (u j) (w j))
    change ∑ j, q j * Comparison.dsq (1 : Matrix n n ℂ) (u j) (w j) = _ at hnest
    rw [hnest, tracialWordLoss]
    calc
      _ ≤ ∑ S : Finset X, μ S * (4 * ∑ x ∈ S, (1 / (S.card : ℝ)) *
          ∑ σ, ρ σ * Comparison.dsq (1 : Matrix n n ℂ) (u (S, x, σ)) (w (S, x, σ))) := by
        refine sum_le_sum fun S _ => mul_le_mul_of_nonneg_left ?_ (hμ.nonneg S)
        rw [Finset.mul_sum]
        refine sum_le_sum fun x _ => ?_
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hdecode (S, x)) (by positivity)
      _ = _ := by
        rw [Finset.mul_sum]
        exact sum_congr rfl fun S _ => by ring
  obtain ⟨F, hF, herr⟩ := relabel_POVM hμ A hA tag J hJ' ev f hR hClass
  refine ⟨F, hF, ?_⟩
  apply Tensor.first_word_error he he1 hR hs hraw
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right herr hD.le

end Papers.LowTotalDegree.TracialFirstEstimate
