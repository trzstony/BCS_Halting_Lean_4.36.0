module

public import Papers.LowTotalDegree.JointStatement
public import Papers.LowTotalDegree.JointCutClosing
public import Papers.LowTotalDegree.CutClosingData
public import Papers.LowTotalDegree.CutCheckIteration
public import Papers.LowTotalDegree.CutEnergyComposition
public import Papers.LowTotalDegree.CutRestoration
public import Papers.LowTotalDegree.CutParameter
public import Papers.LowTotalDegree.ClosingRecurrence
import Mathlib.Tactic

/-! The assembly of the finite-law joint-measurement theorem with the source constants. -/

@[expose] public section

namespace Papers.LowTotalDegree.Joint.Setup

open Matrix Finset Choi ChoiMap Filter
open scoped ComplexOrder

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Nonempty d] [Fintype ι] [DecidableEq ι]
  (S : Setup d ι)

set_option maxHeartbeats 1200000 in
-- The restoration construction combines dependent spectral-cut matrices and real scalars.
private theorem finite_failure_contradiction {A ε ζ c : ℝ} (hA : 1 ≤ A) (hR : S.Rob A ε ζ)
    (hc : 0 < c) (hsmall : ε ^ (1 / 4 : ℝ) + ζ ≤ c ^ 2 / (2 ^ 32 * A ^ 4))
    (hFail : ∀ F, IsPOVM F → S.value F < 1 - c) : False := by
  classical
  obtain ⟨hc1, H, hH, t, -, hn, hCut, hBias⟩ := S.exists_cut_of_small_failure hA hc hR hsmall hFail
  let n := Below hH t
  let _ : Nonempty n := hn
  let V := Vb hH t
  have hV : Vᴴ * V = 1 := Vb_isom hH t
  let Z := S.cutProjection V
  let w : ι × Bool → ℝ := fun j => S.ν j.1
  let D := averageCheckMap w Z
  let k := ⌈16 * A / c⌉₊
  let r := k + k
  have hrdef : rLen A c = r := by simp only [rLen, r, k, Nat.two_mul]
  let T := compPow D r
  let es := (1 / 2 ^ 10 : ℝ) / A
  let E := S.energy (fun _ : Unit => V * Vᴴ)
  let p := (Fintype.card n : ℝ) / Fintype.card d
  let β := S.betaCut V
  let η := S.etaCut V ε ζ
  have hBetaEq : E / p = β := by
    unfold β betaCut p E
    rw [div_div_eq_mul_div, mul_comm]
  have hEtaEq : (E + √ε + ζ) / p = η := by
    unfold η etaCut p E
    rw [div_div_eq_mul_div, mul_comm]
  have hζ := Rob.slack_nonneg S hR
  have hε0 := S.comm_error_nonneg hR.comm
  have hε1 : ε ≤ 1 := by
    by_contra! h
    have he : 1 ≤ ε ^ (1 / 4 : ℝ) := Real.one_le_rpow h.le (by norm_num)
    have hd : (1 : ℝ) ≤ 2 ^ 32 * A ^ 4 := by nlinarith [one_le_pow₀ hA (n := 4)]
    have htop : c ^ 2 / (2 ^ 32 * A ^ 4) < 1 :=
      (div_lt_one (by positivity)).mpr ((pow_lt_one₀ hc.le hc1 (by norm_num)).trans_le hd)
    linarith only [hsmall, htop, he, hζ]
  have hE : 0 ≤ E := S.energy_nonneg _
  have hβ0 : 0 ≤ β := by unfold β betaCut; positivity
  have hη0 : 0 ≤ η := by unfold η etaCut; positivity
  have hβ : β ≤ η := by
    rw [← hBetaEq, ← hEtaEq]
    exact div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg ε]) (by positivity)
  have hη : η ≤ 4 * (ε ^ (1 / 4 : ℝ) + ζ) / c := S.etaCut_le_of_cut hH t hCut
  obtain ⟨hrA, hr32, hb, hb', hb'', hβes⟩ := closing_budgets hA hc hc1 hη0 hβ hsmall hη
  simp only [hrdef] at hrA hr32 hb hb' hb''
  have hr1 : 1 ≤ r := by exact_mod_cast (show (1 : ℝ) ≤ r by linarith)
  have hes : 0 < es := by positivity
  have hw (i : ι × Bool) : 0 ≤ w i := S.ν_nonneg i.1
  have hZ (i : ι × Bool) : (Z i).IsHermitian := (S.cutProjection_psd V i).isHermitian
  have hD : D.PosSemidef := averageCheckMap_pos hw Z
  have hDsa : IsSA D := averageCheckMap_sa w hZ
  have hD1 : ChoiMap.Adm D := by
    unfold ChoiMap.Adm D
    rw [ofChoi_averageCheckMap w hZ]
    simpa only [Matrix.mul_one] using S.sum_cutProjection_sq_le V hV
  have hT : T.PosSemidef := compPow_pos hD r
  have hTsa : IsSA T := compPow_sa hDsa r
  have hT1 : ChoiMap.Adm T := compPow_adm hD hD1 r
  have hmT : 1 - mass T ≤ r * β := by
    have hm := transfer_mass_defect hD hDsa hD1 r
    rw [S.transfer_mass_eq_one_sub_beta V hV] at hm
    convert hm using 1
    ring
  have heT : 2 * S.cutEnergy V T ≤ 22 * (r * η) := by
    have h := S.cutTransfer_power_energy_le V hV hR hε1 hζ hr1
    change S.cutEnergy V T ≤ _ at h
    linarith only [h]
  let K := lowEnergyDomain S V es
  have hK : KHyp K := lowEnergyDomain_KHyp S V es
  have hKnon : K.Nonempty := by
    let Q := atomChoi (1 : Matrix n n ℂ)
    refine ⟨Q, atomChoi_psd _, atomChoi_isSA isHermitian_one, ?_, ?_⟩
    · simp [Q, atomChoi, ofChoi_vec]
    · rw [S.cutEnergy_unit V hV]
      exact hβes.trans (mul_le_of_le_one_left hes.le (by norm_num))
  refine S.cut_comparison hH t (by linarith) hBias k
    (by simpa only [hrdef] using r_mul_c_ge hA hc)
    hKnon (lowEnergyDomain_convex S V es) hK ?_
  intro Φ hΦ
  let Γ := comp (comp Φ T) Φ
  let m := fun j => mass (iteratedCheck w Z j Γ)
  let e := fun j => S.cutEnergy V (iteratedCheck w Z j Γ)
  let Ψ := iteratedCheck w Z r Γ
  let Y := (1 - 1 / 128 : ℝ) • Ψ
  change 11 / 12 ≤ mass Y ∧ ∃ C ∈ closure K, (C - Y).PosSemidef
  have hΦe : S.cutEnergy V Φ ≤ es := hΦ.2.2.2
  have hΦp := hK.psd _ hΦ
  have hΦsa := hK.sa _ hΦ
  have hΦ1 := hK.adm hΦ
  have hΓ : Γ.PosSemidef := comp_posSemidef (comp_posSemidef hΦp hT) hΦp
  have hΓsa : IsSA Γ := by
    unfold IsSA Γ
    rw [conjSwap_comp, conjSwap_comp, hΦsa, hTsa, comp_assoc]
  have hΓ1 : ChoiMap.Adm Γ := comp_adm (comp_posSemidef hΦp hT) (comp_adm hΦp hΦ1 hT1) hΦ1
  have hΓ2 : ChoiMap.Adm (conjSwap Γ) := by rwa [hΓsa]
  have he0 : 0 ≤ e 0 := S.cutEnergy_nonneg V hV hΓ
  have he0' : e 0 ≤ 5 * es := by
    have h0 := S.sqrt_cutEnergy_two_copy_le V hV hΦp hT hΦsa hTsa hΦ1 hT1
    have ht : √(e 0) ≤ 2 * √es + √(S.cutEnergy V T) := by
      exact h0.trans (by have hp := Real.sqrt_le_sqrt hΦe; linarith)
    exact e0_le hes.le he0 ht heT hb''
  have hm0 : 1 - m 0 ≤ r * β := by
    change 1 - mass Γ ≤ _
    rw [mass_two_unital hΦsa (hK.unital _ hΦ)]
    exact hmT
  have hIter (j : ℕ) := S.cutCheck_iter_admissible V hV hΓ hΓ1 hΓ2 j
  have hmstep (j : ℕ) : m j - m (j + 1) ≤ e j + 2 * β := by
    obtain ⟨hp, hL, hRt⟩ := hIter j
    have h := (S.cutCheck_mass_bounds V hV hp hL hRt).2
    change _ ≤ _ + 2 * (E / p) at h
    rw [hBetaEq] at h
    exact h
  have hestep (j : ℕ) : e (j + 1) ≤ (1 - 1 / (2 * A)) * e j + 18 * A * η := by
    obtain ⟨hp, hL, hRt⟩ := hIter j
    have h := S.cutCheck_energy_bound V hV hA hR hp hL hRt
    change _ ≤ _ + 18 * A * ((E + √ε + ζ) / p) at h
    rw [hEtaEq] at h
    exact h
  have hmY : mass Y = (1 - 1 / 128) * m r := mass_convScale _ _
  have hmΨ : m r ≤ 1 := mass_le_one_of_adm (hIter r).2.1
  obtain ⟨hm, he⟩ := closing_recursions hA hη0 hβ m e r hrA hr32 he0 he0' hm0
    hmstep hestep hmY hmΨ hb hb'
  refine ⟨hm, ?_⟩
  have hΨsa : IsSA Ψ := iteratedCheck_sa w hZ r hΓsa
  have hYp : Y.PosSemidef := psd_real_smul (hIter r).1 (by norm_num)
  have hYsa : IsSA Y := isSA_real_smul hΨsa _
  have hGap := scaled_defect_pos (α := 1 / 128) (hIter r).2.1 (by norm_num)
  obtain ⟨C, hCp, hCsa, hC1, heC⟩ :=
    S.exists_cutRestoration V hV hYp hYsa (by norm_num) hGap
  have heY : S.cutEnergy V Y ≤ (1 / 2 ^ 12) * es := by
    have hep : 0 ≤ e r := S.cutEnergy_nonneg V hV (hIter r).1
    unfold Y
    rw [cutEnergy_convScale]
    exact (mul_le_of_le_one_left hep (by norm_num)).trans he
  rw [S.cutEnergy_unit V hV] at heC
  have hBound : S.cutEnergy V (Y + C) ≤
      S.cutEnergy V Y + 128 * (√β + 2 * √(S.cutEnergy V Y)) ^ 2 := by
    convert heC using 1
    ring
  have hCE := (restore_lt hes hBound heY hβes).2
  exact ⟨Y + C, subset_closure ⟨hYp.add hCp, hYsa.add hCsa, hC1, hCE.le⟩,
    by simpa only [add_sub_cancel_left] using hCp⟩

/-- Joint measurement without ordered labels, for a finite sampling law. -/
theorem main_finite {A ε ζ : ℝ} (hA : 1 ≤ A) (hR : S.Rob A ε ζ) :
    S.JointConclusion A ε ζ :=
  S.jointConclusion_of_failure hA hR fun _ hc hs hF =>
    S.finite_failure_contradiction hA hR hc hs hF

end Papers.LowTotalDegree.Joint.Setup
