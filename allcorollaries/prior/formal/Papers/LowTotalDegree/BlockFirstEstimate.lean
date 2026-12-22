module

public import Papers.LowTotalDegree.BlockSignLoss
public import Papers.LowTotalDegree.TracialFirstEstimate
public import Papers.LowTotalDegree.UniformSigns
public import Papers.LowTotalDegree.BlockConstants
import Mathlib.Tactic

/-! General-state Proposition 4.2 for the actual finite block law. -/

@[expose] public section

namespace Papers.LowTotalDegree.GeneralFirstEstimate

open Matrix Finset TracialSignDecoding TracialFirstEstimate
open scoped ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

variable {n X C G P : Type} [Fintype n] [DecidableEq n] [Fintype X] [DecidableEq X]
  [Fintype C] [DecidableEq C] [Nonempty C] [Fintype G] [Nonempty G] [Fintype P] [DecidableEq P]

local notation "q" => FilterIteration.queryWeight

private lemma eV_eq_tracialWordLoss {m : Type*} [Fintype m] [DecidableEq m]
    (μ : Finset X → ℝ) (A : Finset X → G → Matrix m m ℂ)
    (tag : Finset X → G → X → C) (ev : P → X → C) (F : P → Matrix m m ℂ) :
    Merge.eV (q μ) (fun (j : Finset X × X) =>
      Merge.group (fun j g => tag j.1 g j.2) (A j.1) j) (fun j p => ev p j.2) 1 F =
        tracialWordLoss μ A tag F ev := by
  unfold Merge.eV tracialWordLoss
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun S _ => ?_
  rw [← sum_subset (subset_univ S) (fun x _ hx => by simp [FilterIteration.queryWeight, hx]),
    Finset.mul_sum]
  refine sum_congr rfl fun x hx => ?_
  simp only [FilterIteration.queryWeight, hx, ite_true, mul_assoc]
  rfl

/-- The finite block first estimate, with constant 2^27 (1+R). The tracial optimizer sees
the point and sign only. Bob may use any POVM, including the fresh-block averaged predictor. -/
theorem block_first_estimate {μ : Finset X → ℝ} (hμ : IsPairLaw μ)
    (A : Finset X → G → Matrix n n ℂ) (hA : ∀ S, Comparison.IsPOVM (A S))
    (tag : Finset X → G → X → C) (ev : P → X → C) (p₀ : P)
    {χ R : ℝ} (hχ : 0 ≤ χ) (hχ1 : χ ≤ 1 / 2) (hR : 0 ≤ R)
    (hag : ∀ S, μ S ≠ 0 → ∀ g h, (∃ x ∈ S, tag S g x ≠ tag S h x) →
      ((S.filter fun x => tag S g x = tag S h x).card : ℝ) ≤ χ * ((S.card : ℝ) - 1))
    (hClass : ∀ (g : Finset X → G) (a : X → C),
      ∃ P₀, wordDist univ (ev P₀) a ≤ R * ∑ S, μ S * wordDist S a (tag S (g S)))
    (V : Matrix n n ℂ) (N : X → C → Matrix n n ℂ)
    (hV : V.PosSemidef) (hV1 : (V * V).trace.re = 1) (hN : ∀ x, Comparison.IsPOVM (N x)) :
    let M := fun (j : Finset X × X) => Merge.group (fun j g => tag j.1 g j.2) (A j.1) j
    ∃ F : P → Matrix n n ℂ, Comparison.IsPOVM F ∧
      Filter.eX (q μ) Prod.snd M ev V F ≤ EndToEnd.initialConstant R *
        (∑ j : Finset X × X, q μ j * Comparison.dsq V (M j) (N j.2)) ^ (1 / 16 : ℝ) := by
  classical
  let M := fun (j : Finset X × X) => Merge.group (fun j g => tag j.1 g j.2) (A j.1) j
  let T := C → Bool
  let ρ : T → ℝ := uniformSignWeight
  let w := queryWeight μ ρ
  let sa (j : SignedQuery X T) := observe (M (j.1, j.2.1)) j.2.2
  let sb (k : X × T) := observe (N k.1) k.2
  let δ := ∑ j : Finset X × X, q μ j * Comparison.dsq V (M j) (N j.2)
  have hM (j : Finset X × X) : Comparison.IsPOVM (M j) := Merge.group_isPOVM _ (hA j.1) j
  have hA' (j : SignedQuery X T) := observe_bounds (hM (j.1, j.2.1)) j.2.2
  have hB' (k : X × T) := observe_bounds (hN k.1) k.2
  have hw1 : ∑ j, w j = 1 := by
    have h := queryWeight_marginal hμ ρ (fun _ : X × T => (1 : ℝ))
    simp only [mul_one] at h
    have : Nonempty X := Fintype.card_pos_iff.mp (by have := hμ.two_le_card; omega)
    rw [h, TracialSpectral.sum_signQueryWeight ρ uniformSignWeight_sum]
  have hδ : 0 ≤ δ := sum_nonneg fun j _ => mul_nonneg (FilterIteration.query_nonneg hμ j)
    (Comparison.dsq_nonneg hV (hM j) (hN j.2))
  have hδ1 : δ ≤ 1 := by
    rw [← FilterIteration.query_sum hμ]
    refine sum_le_sum fun j _ => ?_
    conv_rhs => rw [← mul_one (q μ j)]
    apply mul_le_mul_of_nonneg_left _ (FilterIteration.query_nonneg hμ j)
    simpa only [hV1] using dsq_le_trace hV (hM j) (hN j.2)
  have hδeq : ∑ j, w j * (1 - (sa j * V * sb j.2 * V).trace.re) / 2 = δ / 2 := by
    simp only [δ, Finset.sum_div, Fintype.sum_prod_type]
    refine sum_congr rfl fun S _ => sum_congr rfl fun x _ => ?_
    calc
      _ = q μ (S, x) * ∑ σ, ρ σ *
          ((1 - (sa (S, x, σ) * V * sb (x, σ) * V).trace.re) / 2) := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun σ _ => ?_
        unfold w queryWeight FilterIteration.queryWeight
        ring
      _ = _ := by
        rw [signed_loss_mean ρ uniformSignWeight_sum (fun (c : C) (σ : T) => σ c)
          uniformSignWeight_orthogonal hV1 (M (S, x)) (N x)]
        ring
  obtain ⟨F, hF, heF⟩ := matrix_first_estimate hV hV1 (q μ) M (fun j p => ev p j.2) p₀
    w (queryWeight_nonneg hμ ρ uniformSignWeight_nonneg) hw1
    (Prod.snd : SignedQuery X T → X × T) sa sb
    (fun j => (hA' j).1) (fun j => (hA' j).2) (fun k => (hB' k).1) (fun k => (hB' k).2)
    hR hδ hδ1 hδeq (fun d W hW H e hH he he₀ => by
      let A' := fun S g => compress W (A S g)
      have hAs (S : Finset X) : Comparison.IsPOVM (A' S) := compress_isPOVM hW (hA S)
      have ht (j : SignedQuery X T) :
          (1 - (compress W (sa j) * H j.2).trace.re / (d + 1 : ℝ)) / 2 =
            TracialSpectral.signDisagreement (A' j.1) (tag j.1)
              (fun σ c => signed (σ c)) H j.2.1 j.2.2 := by
        unfold TracialSpectral.signDisagreement TracialSpectral.aliceSign
        simp only [sa, M]
        rw [observe_group, compress_observe]
        simp only [observe, Fintype.card_fin, Nat.cast_add, Nat.cast_one, A']
      have he1 : e ≤ 1 := by
        rw [he]
        conv_rhs => rw [← hw1]
        refine sum_le_sum fun j _ => ?_
        rw [mul_div_assoc]
        conv_rhs => rw [← mul_one (w j)]
        apply mul_le_mul_of_nonneg_left _ (queryWeight_nonneg hμ ρ uniformSignWeight_nonneg j)
        have ha := contract_compress hW (hA' j).1 (hA' j).2
        have hb := involution_bounds (hH j.2).1 (hH j.2).2
        have hh : (1 - -H j.2).PosSemidef ∧ (1 + -H j.2).PosSemidef := by
          simpa only [sub_neg_eq_add, ← sub_eq_add_neg] using And.intro hb.2 hb.1
        have hk := tracial_signLoss_nonneg ha.1 ha.2 hh.1 hh.2
        simp only [Matrix.mul_neg, trace_neg, Complex.neg_re, neg_div, sub_neg_eq_add,
          Fintype.card_fin, Nat.cast_add, Nat.cast_one] at hk
        dsimp only [sa]
        linarith
      have hLoss : ∑ S : Finset X, μ S * ∑ x ∈ S, (1 / (S.card : ℝ)) * ∑ σ, ρ σ *
          TracialSpectral.signDisagreement (A' S) (tag S) (fun σ c => signed (σ c)) H x σ ≤ e := by
        rw [he]
        simp only [mul_div_assoc, ht, w, queryWeight_nested, le_refl]
      obtain ⟨F, hF, hh⟩ := tracial_first_estimate hμ ρ uniformSignWeight_nonneg
        uniformSignWeight_sum H (fun k => (hH k).1) (fun k => (hH k).2) A' hAs tag
        (fun c σ => σ c) ev uniformSignWeight_orthogonal hχ hχ1 he₀ he1 hR hag hLoss hClass
      refine ⟨F, hF, ?_⟩
      simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at hh
      simp only [M, compress_group]
      change Merge.eV (q μ) (fun i => Merge.group (fun j g => tag j.1 g j.2) (A' i.1) i)
        (fun j p => ev p j.2) 1 F / (d + 1 : ℝ) ≤ _
      rw [eV_eq_tracialWordLoss]
      exact hh)
  refine ⟨F, hF, ?_⟩
  rw [← eV_eq_eX (q μ) Prod.snd M ev hF]
  exact heF

end Papers.LowTotalDegree.GeneralFirstEstimate
