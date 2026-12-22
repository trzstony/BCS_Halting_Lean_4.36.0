module

public import Papers.LowTotalDegree.CutKrausBridge
public import Papers.LowTotalDegree.CheckLeakage
public import Papers.LowTotalDegree.CheckEnergy
import Mathlib.Tactic

/-!
# Mass and energy of the iterated Choi check

The Choi check agrees with each admissible ambient Kraus realization. Consequently the
mass-loss estimate and energy recurrence of the revised label-free note hold for every
iterate, without any choice of a common Kraus decomposition.
-/

@[expose] public section

namespace Papers.LowTotalDegree.Joint.Setup

open Matrix Finset Choi ChoiMap
open scoped ComplexOrder

variable {n d ι : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype d] [DecidableEq d]
  [Nonempty d] [Fintype ι]
variable (S : Setup d ι) (V : Matrix d n ℂ)

local notation "CM" => Matrix (n × n) (n × n) ℂ
local notation "ZCut" => S.cutProjection V
local notation "wCut" => (fun j : ι × Bool => S.ν (Prod.fst j))
local notation "PCut" => (V * Vᴴ)
local notation "pCut" => ((Fintype.card n : ℝ) / Fintype.card d)
local notation "βCut" => (S.energy (fun _ : Unit => PCut) / pCut)

omit [Nonempty n] [Nonempty d] [DecidableEq n] [DecidableEq d] [Fintype d] in
private lemma isHermitian_cutProj : (PCut).IsHermitian := by
  unfold Matrix.IsHermitian
  simp only [conjTranspose_mul, conjTranspose_conjTranspose]

omit [Nonempty n] [Nonempty d] [DecidableEq d] in
private lemma cutProj_mul_self (hV : Vᴴ * V = 1) : PCut * PCut = PCut := by
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul]

omit [Nonempty n] [Nonempty d] in
private lemma cutProj_adm (hV : Vᴴ * V = 1) : Adm (fun _ : Unit => PCut) := by
  have hp : PCutᴴ = PCut := (isHermitian_cutProj V).eq
  have hq := cutEmbed_compl V hV
  apply adm_single
  · rwa [hp, cutProj_mul_self V hV]
  · rwa [hp, cutProj_mul_self V hV]

/-- The Choi energy is the ambient Kraus energy divided by the relative dimension. -/
lemma cutEnergy_choi_div {κ : Type*} [Fintype κ] (hV : Vᴴ * V = 1)
    (W : κ → Matrix n n ℂ) :
    S.cutEnergy V (choi W) = S.energy (fun a => cutEmbed V (W a)) / pCut := by
  have hn : (Fintype.card n : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [div_div_eq_mul_div, eq_div_iff hn]
  linarith only [S.cutEnergy_kraus_scaled V hV W]

/-- The energy is nonnegative on every positive Choi matrix. -/
lemma cutEnergy_nonneg_for_check (hV : Vᴴ * V = 1) {C : CM} (hC : C.PosSemidef) :
    0 ≤ S.cutEnergy V C := by
  obtain ⟨b, hb⟩ := exists_kraus hC
  let W := fun a => unvec (b a)
  have he : C = choi W := hb
  rw [he, S.cutEnergy_choi_div V hV]
  exact div_nonneg (S.energy_nonneg _) (by positivity)

/-- The one-check normalized Choi mass loss is bounded by the current energy and twice the
normalized cut energy. -/
theorem cutCheck_mass_bounds (hV : Vᴴ * V = 1)
    {C : CM} (hC : C.PosSemidef) (hL : ChoiMap.Adm C) (hR : ChoiMap.Adm (conjSwap C)) :
    0 ≤ mass C - mass (agreementCheck wCut ZCut C) ∧
    mass C - mass (agreementCheck wCut ZCut C) ≤ S.cutEnergy V C + 2 * βCut := by
  obtain ⟨W, rfl, hW⟩ := exists_adm_kraus_list hC hL hR
  let K := fun a => cutEmbed V (W a)
  let W' := checkedKraus wCut ZCut W
  have hcheck := agreementCheck_choi_list (w := wCut) (fun j => S.ν_nonneg j.1) ZCut W
  have hLeak := S.lhs_compressed_CW_bounds (isHermitian_cutProj V) (cutProj_mul_self V hV)
    (cutEmbed_adm V hV hW) (fun a => cutEmbed_support V hV (W a))
  have hM0 : lhs K = Fintype.card n * mass (choi W) := lhs_cutEmbed_eq_mass V hV W
  have hM1 : lhs (fun a => PCut * S.CW K a * PCut) =
      Fintype.card n * mass (agreementCheck wCut ZCut (choi W)) := by
    rw [hcheck]
    change lhs (fun a => PCut * S.CW K a * PCut) = Fintype.card n * mass (choi W')
    rw [← lhs_cutEmbed_eq_mass V hV W']
    exact congrArg lhs (funext fun a => (S.cutEmbed_checkedKraus V W a).symm)
  change 0 ≤ lhs K - lhs (fun a => PCut * S.CW K a * PCut) ∧
    lhs K - lhs (fun a => PCut * S.CW K a * PCut) ≤
      Fintype.card d * (S.energy K + 2 * S.energy (fun _ : Unit => PCut)) at hLeak
  rw [hM0, hM1, ← mul_sub] at hLeak
  have hn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hd : (0 : ℝ) < Fintype.card d := by exact_mod_cast Fintype.card_pos
  have hβ : (Fintype.card n : ℝ) * βCut =
      Fintype.card d * S.energy (fun _ : Unit => PCut) := by
    field_simp [hn.ne', hd.ne']
  refine ⟨nonneg_of_mul_nonneg_right hLeak.1 hn, (mul_le_mul_iff_right₀ hn).mp ?_⟩
  calc
    _ ≤ Fintype.card d * (S.energy K + 2 * S.energy (fun _ : Unit => PCut)) := hLeak.2
    _ = Fintype.card n * (S.cutEnergy V (choi W) + 2 * βCut) := by
      have hE := S.cutEnergy_kraus_scaled V hV W
      change (Fintype.card n : ℝ) * S.cutEnergy V (choi W) = Fintype.card d * S.energy K at hE
      linarith only [hE, hβ]

/-- The one-check energy recurrence on positive Choi matrices with bounded marginals. -/
theorem cutCheck_energy_bound (hV : Vᴴ * V = 1) {A ε ζ : ℝ} (hA : 1 ≤ A)
    (hR : S.Rob A ε ζ)
    {C : CM} (hC : C.PosSemidef) (hL : ChoiMap.Adm C) (hRt : ChoiMap.Adm (conjSwap C)) :
    let η := (S.energy (fun _ : Unit => PCut) + √ε + ζ) / pCut
    S.cutEnergy V (agreementCheck wCut ZCut C) ≤
      (1 - 1 / (2 * A)) * S.cutEnergy V C + 18 * A * η := by
  obtain ⟨W, rfl, hW⟩ := exists_adm_kraus_list hC hL hRt
  let K := fun a => cutEmbed V (W a)
  let W' := checkedKraus wCut ZCut W
  have hcheck := agreementCheck_choi_list (w := wCut) (fun j => S.ν_nonneg j.1) ZCut W
  have hK : Adm K := cutEmbed_adm V hV hW
  have hKmass : lhs K / Fintype.card d ≤ pCut := by
    have h := lhs_cutEmbed_eq_mass V hV W
    change lhs K = _ at h
    rw [h]
    exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (mass_le_one_of_adm hL) (by positivity)).trans_eq (mul_one _))
      (by positivity)
  have hcard : (Fintype.card n : ℝ) ≤ Fintype.card d := by
    exact_mod_cast cutEmbed_card_le V hV
  have hm : pCut ≤ 1 := (div_le_one (by positivity)).mpr hcard
  have h := S.energy_compressed_check_le hA (Rob.slack_nonneg S hR) (by positivity) hm hR
    hK hKmass (cutProj_adm V hV)
  have hList : (fun a => cutEmbed V (W' a)) = fun a => PCut * (S.CW K a * PCut) := by
    funext a
    rw [← Matrix.mul_assoc]
    exact S.cutEmbed_checkedKraus V W a
  rw [hcheck, S.cutEnergy_choi_div V hV, S.cutEnergy_choi_div V hV]
  change S.energy (fun a => cutEmbed V (W' a)) / pCut ≤ _
  rw [hList]
  exact h

omit [Nonempty n] [Nonempty d] in
/-- Every iterate stays positive and has both bounded marginals. -/
theorem cutCheck_iter_admissible (hV : Vᴴ * V = 1)
    {C : CM} (hC : C.PosSemidef) (hL : ChoiMap.Adm C) (hR : ChoiMap.Adm (conjSwap C))
    (j : ℕ) :
    let Cj := iteratedCheck wCut ZCut j C
    Cj.PosSemidef ∧ ChoiMap.Adm Cj ∧ ChoiMap.Adm (conjSwap Cj) := by
  induction j with
  | zero => exact ⟨hC, hL, hR⟩
  | succ j ih =>
    exact ⟨agreementCheck_pos (w := wCut) ih.1 (fun j => S.ν_nonneg j.1) ZCut,
      S.agreementCheck_cut_adm V hV ih.1 ih.2.1 ih.2.2⟩

/-- Summing the one-check mass losses telescopes to the iterated mass loss. -/
theorem cutCheck_iter_mass_bound (hV : Vᴴ * V = 1)
    {C : CM} (hC : C.PosSemidef) (hL : ChoiMap.Adm C) (hR : ChoiMap.Adm (conjSwap C))
    (r : ℕ) :
    mass C - mass (iteratedCheck wCut ZCut r C) ≤
      (∑ j ∈ range r, S.cutEnergy V (iteratedCheck wCut ZCut j C)) + 2 * r * βCut := by
  induction r with
  | zero => simp [iteratedCheck]
  | succ r ih =>
    obtain ⟨hP, hAL, hAR⟩ := S.cutCheck_iter_admissible V hV hC hL hR r
    have h := (S.cutCheck_mass_bounds V hV hP hAL hAR).2
    simp only [range_add_one, sum_insert, notMem_range_self, not_false_eq_true, Nat.cast_succ]
    change mass C - mass (agreementCheck wCut ZCut (iteratedCheck wCut ZCut r C)) ≤ _
    linarith only [ih, h]

/-- Both iterated energy bounds of Section 5 follow on the concrete Choi sequence. -/
theorem cutCheck_iter_energy_bounds (hV : Vᴴ * V = 1) {A ε ζ : ℝ} (hA : 1 ≤ A)
    (hR : S.Rob A ε ζ) {C : CM} (hC : C.PosSemidef)
    (hL : ChoiMap.Adm C) (hRt : ChoiMap.Adm (conjSwap C)) :
    let η := (S.energy (fun _ : Unit => PCut) + √ε + ζ) / pCut
    let e := fun j => S.cutEnergy V (iteratedCheck wCut ZCut j C)
    (∀ j, e j ≤ (1 - 1 / (2 * A)) ^ j * e 0 + 36 * A ^ 2 * η) ∧
      ∀ r, ∑ j ∈ range r, e j ≤ 2 * A * e 0 + 36 * A ^ 2 * r * η := by
  dsimp only
  have hζ := Rob.slack_nonneg S hR
  have hη : 0 ≤ (S.energy (fun _ : Unit => PCut) + √ε + ζ) / pCut :=
    div_nonneg (add_nonneg (add_nonneg (S.energy_nonneg _) (Real.sqrt_nonneg _)) hζ)
      (by positivity)
  refine energy_iterate hA hη _ (fun j => ?_) (S.cutEnergy_nonneg_for_check V hV hC)
  obtain ⟨hP, hAL, hAR⟩ := S.cutCheck_iter_admissible V hV hC hL hRt j
  exact S.cutCheck_energy_bound V hV hA hR hP hAL hAR

end Papers.LowTotalDegree.Joint.Setup
