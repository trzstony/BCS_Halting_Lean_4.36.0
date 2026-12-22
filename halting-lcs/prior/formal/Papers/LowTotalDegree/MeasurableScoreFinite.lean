module

public import Papers.LowTotalDegree.JointStatement
import Mathlib.Tactic

/-! Zero padding and compactness of fixed-size positive operator-valued measurements. -/

@[expose] public section

namespace Papers.LowTotalDegree.Joint

open Finset Matrix
open scoped ComplexOrder

variable {d : Type*} [Fintype d] [DecidableEq d]
local notation "M" => Matrix d d ℂ

/-- The source theorem's outcome cap, as a label type that allows zero padding. -/
abbrev ScoreLabel (d : Type*) [Fintype d] := Fin (Fintype.card d ^ 2 + 1)

/-- A finite list of positive measurement effects summing to the identity. -/
def EffectPOVM {J : Type*} [Fintype J] (F : J → M) : Prop :=
  (∀ j, (F j).PosSemidef) ∧ ∑ j, F j = 1

omit [Fintype d] in
theorem isCompact_effectPOVM [Finite d] {J : Type*} [Fintype J] :
    IsCompact {F : J → M | EffectPOVM F} := by
  classical
  let _ := Fintype.ofFinite d
  have hbox : IsCompact (Set.univ.pi fun _ : J => Set.univ.pi fun _ : d =>
      Set.univ.pi fun _ : d => Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
      isCompact_closedBall _ _
  have hcl : IsClosed {F : J → M | EffectPOVM F} := by
    have e : {F : J → M | EffectPOVM F} =
        (⋂ j, (fun F : J → M => F j) ⁻¹' {A : M | A.PosSemidef}) ∩
          {F : J → M | ∑ j, F j = 1} := by
      ext F
      simp [EffectPOVM]
    rw [e]
    exact (isClosed_iInter fun j =>
      (isClosed_setOfPred_posSemidef (n := d) (R := ℂ)).preimage (continuous_apply j)).inter
        (isClosed_eq (continuous_finsetSum _ fun j _ => continuous_apply j) continuous_const)
  refine hbox.of_isClosed_subset hcl fun F hF j _ i _ k _ => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have hdiag (a : d) : (F j a a).re ≤ 1 := by
    have hsum : (∑ t, (F t : M)) = (1 : M) := hF.2
    have h : ∑ t, (F t a a).re = 1 := by
      calc
        _ = (((∑ t, (F t : M)) : M) a a).re := by
          rw [← Complex.re_sum, Matrix.sum_apply (g := fun t => (F t : M))]
        _ = ((1 : M) a a).re := congrArg (fun X : M => (X a a).re) hsum
        _ = 1 := by rw [one_apply_eq, Complex.one_re]
    rw [← h]
    exact single_le_sum (fun t _ => psd_diag_re_nonneg (hF.1 t) a) (mem_univ j)
  have hentry := psd_entry_le (hF.1 j) i k
  linarith [hdiag i, hdiag k]

omit [Fintype d] in
theorem effectPOVM_nonempty {J : Type*} [Fintype J] [Nonempty J] :
    {F : J → M | EffectPOVM F}.Nonempty := by
  classical
  let j₀ : J := Classical.choice inferInstance
  let F (j : J) : M := if j = j₀ then 1 else 0
  refine ⟨F, ⟨fun j => ?_, ?_⟩⟩
  · by_cases h : j = j₀
    · simpa only [F, ite_eq_left h] using (PosSemidef.one : (1 : M).PosSemidef)
    · simpa only [F, ite_eq_right h] using (PosSemidef.zero : (0 : M).PosSemidef)
  · simp [F]

private theorem sum_extend_of_zero {J K G : Type*} [Fintype J] [Fintype K]
    [AddCommMonoid G] (e : J ↪ K) (f : K → G)
    (hf : ∀ j ∉ Set.range e, f j = 0) :
    ∑ j, f j = ∑ i, f (e i) := by
  classical
  calc
    _ = ∑ j ∈ Finset.univ.map e, f j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ h => hf j ?_
      rintro ⟨i, rfl⟩
      exact h (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    _ = _ := Finset.sum_map _ e _

namespace Setup

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Setup d ι)

/-- A sparse finite-sign POVM can be padded to the fixed-length outcome type. Replacing
its given signs by the effectwise optimal finite signs can only increase the value. -/
theorem exists_padded_score {A ε ζ : ℝ} (h : S.JointConclusion A ε ζ) :
    ∃ F : ScoreLabel d → M, EffectPOVM F ∧
      1 - (∑ s, ∑ i, S.ν i * |tauR (F s * S.B i)|) ≤
        2 ^ 16 * A ^ 2 * √(ε ^ (1 / 4 : ℝ) + ζ) := by
  classical
  obtain ⟨G, hG, hcap, hval⟩ := h
  let active := univ.filter fun s => G s ≠ 0
  have hcard : Fintype.card active ≤ Fintype.card (ScoreLabel d) := by
    simpa only [Fintype.card_coe, Fintype.card_fin, active] using hcap
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let F : ScoreLabel d → M := Function.extend e (fun s : active => G s) (fun _ => 0)
  have hin (s : active) : F (e s) = G s := e.injective.extend_apply _ _ _
  have hout (s : ScoreLabel d) (hs : s ∉ Set.range e) : F s = 0 :=
    Function.extend_apply' _ _ _ hs
  have hactive (s : ι → Bool) (hs : s ∉ active) : G s = 0 := by
    simpa [active] using hs
  refine ⟨F, ⟨?_, ?_⟩, ?_⟩
  · intro s
    by_cases hs : s ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hs
      rw [hin]
      exact hG.1 j
    · rw [hout s hs]
      exact PosSemidef.zero
  · rw [sum_extend_of_zero e F hout]
    simp only [hin]
    rw [sum_coe_sort active (fun s => G s)]
    exact (Finset.sum_subset (subset_univ _) fun s _ hs => hactive s hs).trans hG.2
  · apply (sub_le_sub_left ?_ 1).trans hval
    rw [S.value_eq, sum_extend_of_zero e _ (fun s hs => by
      simp [hout s hs, tauR])]
    simp only [hin]
    rw [sum_coe_sort active (fun s => ∑ i, S.ν i * |tauR (G s * S.B i)|)]
    calc
      _ = ∑ s ∈ active, ∑ i, S.ν i * sgn (s i) * tauR (G s * S.B i) := by
        symm
        exact sum_subset (subset_univ _) fun s _ hs => by simp [hactive s hs, tauR]
      _ ≤ ∑ s ∈ active, ∑ i, S.ν i * |tauR (G s * S.B i)| := by
        refine sum_le_sum fun s _ => sum_le_sum fun i _ => ?_
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (S.ν_nonneg i)
        cases hsi : s i
        · simpa [sgn, hsi] using neg_le_abs (tauR (G s * S.B i))
        · simpa [sgn, hsi] using le_abs_self (tauR (G s * S.B i))

end Setup

end Papers.LowTotalDegree.Joint
