module

public import Papers.LowTotalDegree.DualWitness
import Mathlib.Tactic

/-!
# A finite-sign POVM with at most `D² + 1` nonzero effects

Conic Carathéodory reduction preserves the Hermitian coordinate sum and the real objective
simultaneously.
-/

@[expose] public section

namespace Papers.LowTotalDegree.Joint

open Finset Matrix
open scoped ComplexOrder

private theorem sparse_conic_sum {ι M : Type*} [Fintype ι] [AddCommGroup M] [Module ℝ M]
    [Module.Finite ℝ M] (x : ι → M) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i • x i) = ∑ i, x i ∧
      (univ.filter fun i => w i ≠ 0).card ≤ Module.finrank ℝ M := by
  classical
  let good (k : ℕ) : Prop := ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧
    (∑ i, w i • x i) = ∑ i, x i ∧ (univ.filter fun i => w i ≠ 0).card = k
  have hex : ∃ k, good k :=
    ⟨Fintype.card ι, fun _ => 1, fun _ => zero_le_one, by simp, by simp⟩
  obtain ⟨w, hw, hsum, hk⟩ := Nat.find_spec hex
  let active : Finset ι := univ.filter fun i => w i ≠ 0
  by_cases hle : active.card ≤ Module.finrank ℝ M
  · exact ⟨w, hw, hsum, hle⟩
  have hdim : Module.finrank ℝ M < Module.finrank ℝ (active → ℝ) := by
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] using lt_of_not_ge hle
  let g : (active → ℝ) →ₗ[ℝ] M :=
    ∑ i : active, (LinearMap.proj i).smulRight (w i • x i)
  obtain ⟨b, hb, hb0⟩ := (Submodule.ne_bot_iff _).mp
    (LinearMap.ker_ne_bot_of_finrank_lt (f := g) hdim)
  have hbz : ∑ i : active, b i • (w i • x i) = 0 := by
    simpa [g, LinearMap.mem_ker, LinearMap.sum_apply] using hb
  obtain ⟨j, hj⟩ : ∃ j : active, b j ≠ 0 := by
    by_contra! hall
    exact hb0 (funext hall)
  let σ : ℝ := if b j < 0 then 1 else -1
  let b' (i : active) := σ * b i
  have hbneg : b' j < 0 := by
    by_cases h : b j < 0
    · simp [b', σ, h]
    · have hpos := (le_of_not_gt h).lt_of_ne hj.symm
      simpa [b', σ, h] using hpos
  obtain ⟨j₀, -, hj₀⟩ := exists_min_image univ b' ⟨j, mem_univ _⟩
  have hjneg := (hj₀ j (mem_univ _)).trans_lt hbneg
  let t := -1 / b' j₀
  have ht : 0 < t := div_pos_of_neg_of_neg (by norm_num) hjneg
  have htj : t * b' j₀ = -1 := div_mul_cancel₀ _ hjneg.ne
  have hb'z : ∑ i : active, b' i • (w i • x i) = 0 := by
    simp only [b', mul_smul, ← Finset.smul_sum, hbz, smul_zero]
  have ht_nn (i : active) : 0 ≤ 1 + t * b' i := by
    linarith [mul_le_mul_of_nonneg_left (hj₀ i (mem_univ i)) ht.le]
  let w' (i : ι) := if hi : i ∈ active then (1 + t * b' ⟨i, hi⟩) * w i else 0
  have hw' (i : ι) : 0 ≤ w' i := by
    unfold w'
    split
    · exact mul_nonneg (ht_nn _) (hw i)
    · exact le_rfl
  have hw'0 (i : ι) (hi : i ∉ active) : w' i = 0 := by simp [w', hi]
  have hw'j : w' j₀ = 0 := by simp [w', j₀.property, htj]
  have hw0 (i : ι) (hi : i ∉ active) : w i = 0 := by
    simpa [active] using hi
  have hw'act (i : active) : w' i = (1 + t * b' i) * w i := dite_eq_left i.property
  have hsum' : ∑ i, w' i • x i = ∑ i, w i • x i := by
    calc
      _ = ∑ i ∈ active, w' i • x i := by
        symm
        exact sum_subset (subset_univ _) (fun i _ hi => by rw [hw'0 i hi, zero_smul])
      _ = ∑ i : active, w' i • x i := (sum_coe_sort active (fun i => w' i • x i)).symm
      _ = ∑ i : active, w i • x i := by
        simp only [hw'act, mul_smul, add_smul, one_smul,
          Finset.sum_add_distrib, ← Finset.smul_sum, hb'z, smul_zero, add_zero]
      _ = ∑ i ∈ active, w i • x i := sum_coe_sort active (fun i => w i • x i)
      _ = _ := sum_subset (subset_univ _) (fun i _ hi => by rw [hw0 i hi, zero_smul])
  have hsub : (univ.filter fun i => w' i ≠ 0) ⊆ active.erase j₀ := by
    intro i hi
    have hne := (mem_filter.mp hi).2
    exact mem_erase.mpr ⟨fun e => hne (e ▸ hw'j), by_contra (fun hn => hne (hw'0 i hn))⟩
  have hlt : (univ.filter fun i => w' i ≠ 0).card < Nat.find hex := by
    have hlt' := (card_le_card hsub).trans_lt (card_erase_lt_of_mem j₀.property)
    exact hlt'.trans_eq hk
  exact False.elim (Nat.find_min hex hlt ⟨w', hw', hsum'.trans hsum, rfl⟩)

namespace Setup

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι] [DecidableEq ι] (S : Setup d ι)

/-- Any POVM can be sparsified without changing its correlation. -/
theorem exists_sparse_POVM (F : (ι → Bool) → Matrix d d ℂ) (hF : IsPOVM F) :
    ∃ G : (ι → Bool) → Matrix d d ℂ, IsPOVM G ∧ S.value G = S.value F ∧
      (univ.filter fun s => G s ≠ 0).card ≤ Fintype.card d ^ 2 + 1 := by
  classical
  let x (s : ι → Bool) : (d × d → ℝ) × ℝ :=
    (coordMap (F s), tauR (F s * S.As s))
  obtain ⟨w, hw, hsum, hcard⟩ := sparse_conic_sum x
  let G (s : ι → Bool) := (w s : ℂ) • F s
  have hG (s : ι → Bool) : (G s).PosSemidef := (hF.1 s).smul (by exact_mod_cast hw s)
  have hcoords : coordMap (∑ s, G s) = coordMap (∑ s, F s) := by
    have h := congrArg Prod.fst hsum
    simpa only [x, Prod.fst_sum, Prod.smul_fst, map_sum, G, ← rsmul, map_smul]
      using h
  have hsumG : ∑ s, G s = ∑ s, F s := by
    apply sub_eq_zero.mp
    have hHG : (∑ s, G s).PosSemidef := posSemidef_sum _ fun s _ => hG s
    have hHF : (∑ s, F s).PosSemidef := posSemidef_sum _ fun s _ => hF.1 s
    refine eq_zero_of_coordMap (hHG.isHermitian.sub hHF.isHermitian) ?_
    rw [map_sub, hcoords, sub_self]
  have hval : S.value G = S.value F := by
    have h := congrArg Prod.snd hsum
    simpa only [x, Prod.snd_sum, Prod.smul_snd, smul_eq_mul, value, G,
      Matrix.smul_mul, tauR_smul_real] using h
  have hsub : (univ.filter fun s => G s ≠ 0) ⊆ univ.filter fun s => w s ≠ 0 := by
    intro s hs
    refine mem_filter.mpr ⟨mem_univ _, fun hz => (mem_filter.mp hs).2 ?_⟩
    simp [G, hz]
  refine ⟨G, ⟨hG, hsumG.trans hF.2⟩, hval, (card_le_card hsub).trans ?_⟩
  simpa only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
    Fintype.card_prod, Module.finrank_self, pow_two] using hcard

/-- An optimal finite-sign POVM can be chosen with at most `D² + 1` nonzero effects. -/
theorem exists_opt_sparse :
    ∃ F : (ι → Bool) → Matrix d d ℂ, IsPOVM F ∧
      (∀ G, IsPOVM G → S.value G ≤ S.value F) ∧
      (univ.filter fun s => F s ≠ 0).card ≤ Fintype.card d ^ 2 + 1 := by
  obtain ⟨F, hF, hopt⟩ := S.exists_opt
  obtain ⟨G, hG, hval, hcard⟩ := S.exists_sparse_POVM F hF
  exact ⟨G, hG, fun H hH => (hopt H hH).trans_eq hval.symm, hcard⟩

end Setup

end Papers.LowTotalDegree.Joint
