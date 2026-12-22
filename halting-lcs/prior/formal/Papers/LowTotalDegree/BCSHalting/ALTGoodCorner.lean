module

public import Papers.LowTotalDegree.BCSHalting.ALTBadCornerBudgets
public import Papers.LowTotalDegree.BCSHalting.ALTProjectionImprove
import Mathlib.Tactic

/-! The actual matrix-coordinate conclusion of ALT Theorem 2.4, from
uniform smoothing estimates, using one maximal union of exceptional
atoms. No assumption about internality or spectral doubling is made. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTGoodCorner

open Matrix Finset ALTMaximalBadFamily ALTSignedMatrixFamily
open ALTBadCornerBudgets ALTProjectionThreshold ALTProjectionTrace ALTNormalizedCoarea
open ALTEnergyVectors ALTProjectionImprove
open scoped ComplexOrder Matrix.Norms.Frobenius

variable {n k : Type} [Fintype n] [DecidableEq n] [Fintype k]
  [Nonempty n] [Nonempty k]

theorem exceptional_mass_le (κ α β : ℝ) (_hκ : 0 < κ) (hκ' : κ ≤ 1)
    (hα : 0 < α) (hα' : α ≤ 1) (hβ : 0 ≤ β) (hβα : β ≤ α ^ 2 / 64) :
    κ * β ^ 2 / α + 36 * β ^ 2 / α ^ 2 ≤ α := by
  have he : β ^ 2 ≤ (α ^ 2 / 64) ^ 2 := pow_le_pow_left₀ hβ hβα 2
  have hA : κ * β ^ 2 / α ≤ α ^ 3 / 4096 := by
    calc
      _ ≤ 1 * (α ^ 2 / 64) ^ 2 / α := by gcongr
      _ = _ := by field_simp; ring
  have hB : 36 * β ^ 2 / α ^ 2 ≤ 36 * α ^ 2 / 4096 := by
    calc
      _ ≤ 36 * (α ^ 2 / 64) ^ 2 / α ^ 2 := by gcongr
      _ = _ := by field_simp; ring
  have hα2 : α ^ 2 ≤ α := by nlinarith [mul_nonneg hα.le (sub_nonneg.mpr hα')]
  have hα3 : α ^ 3 ≤ α := by nlinarith [mul_le_mul_of_nonneg_left hα2 hα.le]
  linarith

omit [Nonempty n] [Nonempty k] in
theorem exists_good_corner (U : k → unitary (M n)) (Φ : M n →ₗ[ℂ] M n)
    (κ α β : ℝ) (hκ : 0 < κ) (hκ' : κ ≤ 1) (hα : 0 < α) (hα' : α ≤ 1)
    (hβ : 0 ≤ β) (hβα : β ≤ α ^ 2 / 64) (hΦ : UniformControls U Φ κ β) :
    ∃ R : M n, Proj R ∧ normalizedTrace (1 - R) ≤ α ∧
      ∀ P : M n, Proj P → P ≠ 0 → P * R = P →
        ¬ DistanceBad U Φ κ α P ∧ ¬ EnergyBad U Φ α P := by
  classical
  let bad (P : M n) := DistanceBad U Φ κ α P ∨ EnergyBad U Φ α P
  obtain ⟨m, p, hp, hMax⟩ := exists_maximal_family bad
  let S := ∑ j, p j
  let R := 1 - S
  have hS : Proj S := family_sum_proj hp
  have hR : Proj R := complement_projection S hS.1 hS.2
  let A (j : Fin m) := DistanceBad U Φ κ α (p j)
  have orthSub (B : Fin m → Prop) (i j : Subtype B) (hij : i ≠ j) :
      p i.1 * p j.1 = 0 := hp.orthogonal _ _ (fun he => hij (Subtype.ext he))
  have h1 := distance_bad_budget U Φ κ α β hκ hα hβ hΦ (fun i : Subtype A => p i.1)
    (fun i => hp.proj i.1) (orthSub A) (fun i => i.2)
  have h2 := energy_bad_budget U Φ κ α β hα hΦ (fun i : {j // ¬ A j} => p i.1)
    (fun i => hp.proj i.1) (orthSub (fun i => ¬ A i)) (fun i => (hp.bad i.1).resolve_left i.2)
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ A
    (fun i => normalizedTrace (p i))
  rw [← Finset.sum_subtype_eq_sum_filter, ← Finset.sum_subtype_eq_sum_filter] at hsplit
  have hsplit' :
      (∑ i : Subtype A, normalizedTrace (p i.1)) +
        (∑ i : {j // ¬ A j}, normalizedTrace (p i.1)) = ∑ j, normalizedTrace (p j) := by
    simpa only [Finset.subtype_univ] using hsplit
  have hm := (add_le_add h1 h2).trans (exceptional_mass_le κ α β hκ hκ' hα hα' hβ hβα)
  rw [hsplit'] at hm
  refine ⟨R, hR, ?_, fun P hP hn hPR => not_or.mp (hMax P hP hn hPR)⟩
  change normalizedTrace (1 - (1 - S)) ≤ α
  rw [sub_sub_cancel]
  simpa only [normalizedTrace, S, Matrix.trace_sum, Complex.re_sum, Finset.sum_div] using hm

theorem coordinate_improvement (U : k → unitary (M n)) (Φ : M n →ₗ[ℂ] M n)
    (κ α β : ℝ) (hκ : 0 < κ) (hκ' : κ ≤ 1) (hα : 0 < α) (hα' : α ≤ 1)
    (hβ : 0 ≤ β) (hβα : β ≤ α ^ 2 / 64) (hΦ : UniformControls U Φ κ β)
    (hPos : ∀ P, Proj P → (Φ P).PosSemidef)
    (hTr : ∀ P, Proj P → normalizedTrace (Φ P) = normalizedTrace P) :
    ∃ R : M n, Proj R ∧ normalizedTrace (1 - R) ≤ α ∧
      ∀ P : M n, Proj P → P * R = P → normalizedEnergy U P ≤ κ * normalizedTrace P / 64 →
        ∃ F : M n, Proj F ∧
          normalizedDistSq P F ≤ (36 / κ) * normalizedEnergy U P ∧
          (1 / 3) * normalizedTrace P ≤ normalizedTrace F ∧
          normalizedTrace F ≤ (5 / 3) * normalizedTrace P ∧
          normalizedEnergy U F ≤ α * normalizedTrace P := by
  obtain ⟨R, hR, hRt, hBad⟩ := exists_good_corner U Φ κ α β hκ hκ' hα hα' hβ hβα hΦ
  refine ⟨R, hR, hRt, fun P hP hPR hE => ?_⟩
  have ht := normalizedTrace_nonneg P (projection_pos P hP.1 hP.2)
  have he : 0 ≤ normalizedEnergy U P := (energyVec_norm_sq U P) ▸ sq_nonneg ‖energyVec U P‖
  have hSame (h : normalizedEnergy U P ≤ α * normalizedTrace P) :
      ∃ F : M n, Proj F ∧
        normalizedDistSq P F ≤ (36 / κ) * normalizedEnergy U P ∧
        (1 / 3) * normalizedTrace P ≤ normalizedTrace F ∧
        normalizedTrace F ≤ (5 / 3) * normalizedTrace P ∧
        normalizedEnergy U F ≤ α * normalizedTrace P := by
    refine ⟨P, hP, ?_, by linarith, by linarith, h⟩
    simp only [normalizedDistSq, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div]
    exact mul_nonneg (div_nonneg (by norm_num) hκ.le) he
  by_cases hn : P = 0
  · apply hSame
    have hz : normalizedEnergy U P = 0 := by rw [← energyVec_norm_sq, hn, map_zero, norm_zero]; ring
    rw [hz]
    positivity
  by_cases hSmall : normalizedEnergy U P ≤ α * normalizedTrace P
  · exact hSame hSmall
  have hgood := hBad P hP hn hPR
  have hD : ‖residualVec Φ P‖ ≤ 2 * ‖gapEnergyVec U κ P‖ :=
    le_of_not_gt fun h => hgood.1 ⟨(le_of_not_ge hSmall), h⟩
  have hD2 := pow_le_pow_left₀ (norm_nonneg _) hD 2
  rw [residualVec_norm_sq, mul_pow, gapEnergyVec_norm_sq U κ hκ.le] at hD2
  have hDist : normalizedDistSq P (Φ P) ≤ (4 / κ) * normalizedEnergy U P :=
    hD2.trans_eq (by ring)
  obtain ⟨F, hF, hF₂, hd, htl, htu, hfE⟩ := improve_good_projection U P (Φ P)
    hP.1 hP.2 (hPos P hP) κ α hκ hα.le (hTr P hP) hDist (le_of_not_gt hgood.2) hE
  exact ⟨F, ⟨hF, hF₂⟩, hd, htl, htu, hfE⟩

end Papers.LowTotalDegree.BCSHalting.ALTGoodCorner
