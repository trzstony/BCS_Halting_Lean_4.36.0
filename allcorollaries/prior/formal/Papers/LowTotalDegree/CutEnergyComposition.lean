module

public import Papers.LowTotalDegree.CutKrausBridge
import Mathlib.Tactic

/-! Triangle inequality for the square-root energy of compositions of admissible cut maps. -/

@[expose] public section

namespace Papers.LowTotalDegree.Joint

open Matrix Finset Choi ChoiMap
open scoped ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

variable {n d ι : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  [Fintype d] [DecidableEq d] [Nonempty d] [Fintype ι]
variable (S : Setup d ι) (V : Matrix d n ℂ)

local notation "CM" => Matrix (n × n) (n × n) ℂ

lemma comp_choi_kraus {κ κ' : Type*} [Fintype κ] [Fintype κ'] (K : κ → Matrix n n ℂ)
    (W : κ' → Matrix n n ℂ) :
    comp (choi K) (choi W) = choi (fun a : κ × κ' => K a.1 * W a.2) := by
  apply ofChoi_injective
  ext X : 1
  simp only [ofChoi_comp, LinearMap.comp_apply, ofChoi_choi, Finset.mul_sum, Finset.sum_mul,
    conjTranspose_mul, Matrix.mul_assoc, Fintype.sum_prod_type]

lemma Setup.energy_cutEmbed_eq_ratio (hV : Vᴴ * V = 1) {κ : Type*} [Fintype κ]
    (W : κ → Matrix n n ℂ) :
    S.energy (fun a => cutEmbed V (W a)) =
      ((Fintype.card n : ℝ) / Fintype.card d) * S.cutEnergy V (choi W) := by
  have hd : (Fintype.card d : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply mul_left_cancel₀ hd
  rw [← S.cutEnergy_kraus_scaled V hV W]
  field_simp

/-- A cut composition has square-root energy at most the sum of those of the factors. -/
theorem Setup.sqrt_cutEnergy_comp_le (hV : Vᴴ * V = 1) {C D : CM}
    (hC : C.PosSemidef) (hD : D.PosSemidef)
    (hC1 : ChoiMap.Adm C) (hC2 : ChoiMap.Adm (conjSwap C))
    (hD1 : ChoiMap.Adm D) (hD2 : ChoiMap.Adm (conjSwap D)) :
    √(S.cutEnergy V (comp C D)) ≤ √(S.cutEnergy V C) + √(S.cutEnergy V D) := by
  classical
  obtain ⟨K, rfl, hK⟩ := exists_adm_kraus_list hC hC1 hC2
  obtain ⟨W, rfl, hW⟩ := exists_adm_kraus_list hD hD1 hD2
  have h := S.sqrt_energy_prod_le (cutEmbed_adm V hV hK) (cutEmbed_adm V hV hW)
  simp only [cutEmbed_mul V hV, S.energy_cutEmbed_eq_ratio V hV, ← comp_choi_kraus] at h
  have hq : 0 < (Fintype.card n : ℝ) / Fintype.card d :=
    div_pos (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast Fintype.card_pos)
  simp only [Real.sqrt_mul hq.le, ← mul_add] at h
  exact le_of_mul_le_mul_left h (Real.sqrt_pos_of_pos hq)

/-- Square-root energy for the paper's two-copy term, with two appearances of the same map. -/
theorem Setup.sqrt_cutEnergy_two_copy_le (hV : Vᴴ * V = 1) {C D : CM}
    (hC : C.PosSemidef) (hD : D.PosSemidef) (hCS : IsSA C) (hDS : IsSA D)
    (hC1 : ChoiMap.Adm C) (hD1 : ChoiMap.Adm D) :
    √(S.cutEnergy V (comp (comp C D) C)) ≤ 2 * √(S.cutEnergy V C) + √(S.cutEnergy V D) := by
  have hC2 : ChoiMap.Adm (conjSwap C) := by rwa [hCS]
  have hD2 : ChoiMap.Adm (conjSwap D) := by rwa [hDS]
  have hCD := S.sqrt_cutEnergy_comp_le V hV hC hD hC1 hC2 hD1 hD2
  have hCD1 : ChoiMap.Adm (comp C D) := comp_adm hC hC1 hD1
  have hCD2 : ChoiMap.Adm (conjSwap (comp C D)) := by
    rw [conjSwap_comp, hCS, hDS]
    exact comp_adm hD hD1 hC1
  have h := S.sqrt_cutEnergy_comp_le V hV (comp_posSemidef hC hD) hC hCD1 hCD2 hC1 hC2
  linarith

end Papers.LowTotalDegree.Joint
