module

public import Papers.LowTotalDegree.CutEnergyComposition
public import Papers.LowTotalDegree.RestoreEnergy
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

/-! The correction by the positive square root of the cut-channel defect. -/

@[expose] public section

namespace Papers.LowTotalDegree.Joint

open Matrix Finset Choi ChoiMap
open scoped ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

variable {n d ι : Type*} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d] [Fintype ι]
variable (S : Setup d ι) (V : Matrix d n ℂ)

local notation "CM" => Matrix (n × n) (n × n) ℂ

lemma cutEmbed_sub (X Y : Matrix n n ℂ) :
    cutEmbed V (X - Y) = cutEmbed V X - cutEmbed V Y := by
  simp only [cutEmbed, Matrix.mul_sub, Matrix.sub_mul]

lemma cutEmbed_smul (c : ℂ) (X : Matrix n n ℂ) :
    cutEmbed V (c • X) = c • cutEmbed V X := by
  simp only [cutEmbed, Matrix.mul_smul, Matrix.smul_mul]

lemma cutEmbed_one : cutEmbed V (1 : Matrix n n ℂ) = V * Vᴴ := by
  simp only [cutEmbed, Matrix.mul_one]

lemma cutEmbed_psd {X : Matrix n n ℂ} (hX : X.PosSemidef) : (cutEmbed V X).PosSemidef :=
  hX.mul_mul_conjTranspose_same V

lemma choi_atom (K : Matrix n n ℂ) : choi (fun _ : Unit => K) = atomChoi K := by
  simp only [choi, Fintype.sum_unique]
  rfl

lemma Setup.cutEnergy_add (C D : CM) :
    S.cutEnergy V (C + D) = S.cutEnergy V C + S.cutEnergy V D := by
  simp only [Setup.cutEnergy, Setup.cutCorr, mass, ofChoi_add, LinearMap.add_apply,
    Matrix.trace_add, Complex.add_re, mul_add, Finset.sum_add_distrib]
  ring

lemma Setup.cutEnergy_nonneg [Nonempty d] [Nonempty n] (hV : Vᴴ * V = 1)
    {C : CM} (hC : C.PosSemidef) : 0 ≤ S.cutEnergy V C := by
  obtain ⟨b, hb⟩ := exists_kraus hC
  let W := fun a => unvec (b a)
  have he : C = choi W := hb
  rw [he]
  have hn : 0 < (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos
  refine nonneg_of_mul_nonneg_right ?_ hn
  rw [S.cutEnergy_kraus_scaled V hV W]
  exact mul_nonneg (Nat.cast_nonneg _) (S.energy_nonneg _)

open scoped MatrixOrder in
lemma cutEmbed_sqrtM (hV : Vᴴ * V = 1) {F : Matrix n n ℂ} (hF : F.PosSemidef) :
    cutEmbed V (Spec.sqrtM hF.isHermitian) = Spec.sqrtM (cutEmbed_psd V hF).isHermitian := by
  have hleg := cutEmbed_psd V (Spec.sqrtM_psd hF.isHermitian)
  have hreg := Spec.sqrtM_psd (cutEmbed_psd V hF).isHermitian
  have hleftr : CFC.sqrt (cutEmbed V F) = cutEmbed V (Spec.sqrtM hF.isHermitian) :=
    (CFC.sqrt_eq_iff _ _ (cutEmbed_psd V hF).nonneg hleg.nonneg).2 (by
      rw [cutEmbed_mul V hV, Spec.sqrtM_mul_self _ hF])
  have hrightr : CFC.sqrt (cutEmbed V F) = Spec.sqrtM (cutEmbed_psd V hF).isHermitian :=
    (CFC.sqrt_eq_iff _ _ (cutEmbed_psd V hF).nonneg hreg.nonneg).2
      (Spec.sqrtM_mul_self _ (cutEmbed_psd V hF))
  exact hleftr.symm.trans hrightr

/-- Zero extension creates no nonzero eigenvalues smaller than the cut spectral gap. -/
lemma cutEmbed_ev_gap (hV : Vᴴ * V = 1) {α : ℝ} {F : Matrix n n ℂ}
    (hF : F.PosSemidef) (hα : (F - (α : ℂ) • 1).PosSemidef) (k : d) :
    Spec.ev (cutEmbed_psd V hF).isHermitian k = 0 ∨
      α ≤ Spec.ev (cutEmbed_psd V hF).isHermitian k := by
  let h := (cutEmbed_psd V hF).isHermitian
  by_cases hk : Spec.ev h k = 0
  · exact Or.inl hk
  right
  have hP : (V * Vᴴ) * cutEmbed V F = cutEmbed V F := by
    rw [← cutEmbed_one V, cutEmbed_mul V hV, Matrix.one_mul]
  have hPk : (V * Vᴴ) *ᵥ Spec.e h k = Spec.e h k := by
    have hp := congrArg (fun A : Matrix d d ℂ => A *ᵥ Spec.e h k) hP
    rw [← mulVec_mulVec, Spec.mulVec_e h k, mulVec_smul] at hp
    funext j
    exact mul_left_cancel₀ (by exact_mod_cast hk : (Spec.ev h k : ℂ) ≠ 0) (congrFun hp j)
  have hgap := (cutEmbed_psd V hα).dotProduct_mulVec_nonneg (Spec.e h k)
  rw [cutEmbed_sub, cutEmbed_smul, cutEmbed_one, sub_mulVec, dotProduct_sub, ← Spec.ev_eq h,
    smul_mulVec, hPk, dotProduct_smul, Spec.orth h] at hgap
  simp only [ite_true, smul_eq_mul, mul_one] at hgap
  have hreal := (Complex.nonneg_iff.mp hgap).1
  simp only [Complex.sub_re, Complex.ofReal_re] at hreal
  exact sub_nonneg.mp hreal

/-- The ambient square-root correction costs at most the ambient defect energy divided by
the minimum nonzero eigenvalue. -/
lemma Setup.cutEmbed_sqrtEnergy_le (hV : Vᴴ * V = 1) {α : ℝ} (hα : 0 < α)
    {F : Matrix n n ℂ} (hF : F.PosSemidef) (hFgap : (F - (α : ℂ) • 1).PosSemidef) :
    S.energy (fun _ : Unit => cutEmbed V (Spec.sqrtM hF.isHermitian)) ≤
      S.energy (fun _ : Unit => cutEmbed V F) / α := by
  have hRoot := S.energy_sqrtM_le_of_gap (cutEmbed_psd V hF).isHermitian hα
    (cutEmbed_ev_gap V hV hF hFgap)
  rwa [← cutEmbed_sqrtM V hV hF] at hRoot

/-- Estimate the ambient energy of the embedded defect and then its positive square root. -/
lemma Setup.cutEmbed_defectEnergy_le (hV : Vᴴ * V = 1) {Y : CM} (hY : Y.PosSemidef)
    (hSA : IsSA Y) {α : ℝ} (hα : 0 < α) (hF : (1 - ofChoi Y 1).PosSemidef)
    (hFgap : ((1 - ofChoi Y 1) - (α : ℂ) • 1).PosSemidef) :
    ∃ W : n × n → Matrix n n ℂ, Y = choi W ∧
      S.energy (fun _ : Unit => cutEmbed V (Spec.sqrtM hF.isHermitian)) ≤
        (√(S.energy (fun _ : Unit => cutEmbed V (1 : Matrix n n ℂ))) +
          2 * √(S.energy (fun a => cutEmbed V (W a)))) ^ 2 / α := by
  classical
  have h1 : ChoiMap.Adm Y := hF
  obtain ⟨W, hW, hWa⟩ := exists_adm_kraus_list hY h1 (by rwa [hSA])
  let L : n × n → Matrix d d ℂ := fun a => cutEmbed V (W a)
  have hGram := S.energy_gram_le (W := L) (cutEmbed_adm V hV hWa)
  have hG : cutEmbed V (ofChoi Y 1) = ∑ a, L a * (L a)ᴴ := by
    rw [hW, ofChoi_choi, cutEmbed_sum]
    simp only [L, Matrix.mul_one, cutEmbed_adjoint, cutEmbed_mul V hV]
  rw [← hG] at hGram
  have hTri := S.sqrt_energy_sub_le (cutEmbed V (1 : Matrix n n ℂ))
    (cutEmbed V (ofChoi Y 1))
  rw [← cutEmbed_sub V] at hTri
  have hA := Real.sqrt_le_sqrt hGram
  have h4 : √(4 : ℝ) = 2 := by norm_num
  rw [Real.sqrt_mul (show (0 : ℝ) ≤ 4 by norm_num), h4] at hA
  have hSq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hTri.trans (add_le_add (le_refl _) hA)) 2
  rw [Real.sq_sqrt (S.energy_nonneg _)] at hSq
  refine ⟨W, hW, (S.cutEmbed_sqrtEnergy_le V hV hα hF hFgap).trans ?_⟩
  exact div_le_div_of_nonneg_right hSq hα.le

/-- A self-adjoint CP cut map with a uniform marginal gap can be completed by one
positive Hermitian Kraus operator, with controlled energy relative to the ambient observables. -/
theorem Setup.exists_cutRestoration [Nonempty d] [Nonempty n] (hV : Vᴴ * V = 1)
    {Y : CM} (hY : Y.PosSemidef) (hSA : IsSA Y) {α : ℝ} (hα : 0 < α)
    (hgap : (((1 - α : ℝ) : ℂ) • 1 - ofChoi Y 1).PosSemidef) :
    ∃ E : CM, E.PosSemidef ∧ IsSA E ∧ ofChoi (Y + E) 1 = 1 ∧
      S.cutEnergy V (Y + E) ≤ S.cutEnergy V Y +
        (√(S.cutEnergy V (atomChoi (1 : Matrix n n ℂ))) + 2 * √(S.cutEnergy V Y)) ^ 2 / α := by
  classical
  let F : Matrix n n ℂ := 1 - ofChoi Y 1
  have hFgap : (F - (α : ℂ) • 1).PosSemidef := by
    convert hgap using 1
    rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    unfold F
    abel
  have hF : F.PosSemidef := by
    have hx : ((α : ℂ) • (1 : Matrix n n ℂ)).PosSemidef :=
      PosSemidef.one.smul (by exact_mod_cast hα.le)
    simpa only [sub_add_cancel] using hFgap.add hx
  let K := Spec.sqrtM hF.isHermitian
  refine ⟨atomChoi K, atomChoi_psd _, atomChoi_isSA (Spec.sqrtM_herm _), ?_, ?_⟩
  · rw [ofChoi_add, LinearMap.add_apply, atomChoi, ofChoi_vec, mul_one]
    change ofChoi Y 1 + Spec.sqrtM hF.isHermitian * (Spec.sqrtM hF.isHermitian)ᴴ = 1
    rw [(Spec.sqrtM_herm _).eq, Spec.sqrtM_mul_self _ hF]
    unfold F
    abel
  obtain ⟨W, hW, hAm⟩ := S.cutEmbed_defectEnergy_le V hV hY hSA hα hF hFgap
  change S.energy (fun _ : Unit => cutEmbed V K) ≤ _ at hAm
  have hcn : 0 < (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcd : 0 < (Fintype.card d : ℝ) := by exact_mod_cast Fintype.card_pos
  let q : ℝ := (Fintype.card n : ℝ) / Fintype.card d
  have hq : 0 < q := div_pos hcn hcd
  rw [S.energy_cutEmbed_eq_ratio V hV (fun _ : Unit => K),
    S.energy_cutEmbed_eq_ratio V hV (fun _ : Unit => (1 : Matrix n n ℂ)),
    S.energy_cutEmbed_eq_ratio V hV W, choi_atom, choi_atom, ← hW] at hAm
  have hp : q * S.cutEnergy V (atomChoi K) ≤
      q * ((√(S.cutEnergy V (atomChoi (1 : Matrix n n ℂ))) + 2 * √(S.cutEnergy V Y)) ^ 2 / α) := by
    refine hAm.trans_eq ?_
    change (√(q * S.cutEnergy V (atomChoi (1 : Matrix n n ℂ))) +
      2 * √(q * S.cutEnergy V Y)) ^ 2 / α = _
    simp only [Real.sqrt_mul hq.le]
    rw [show √q * √(S.cutEnergy V (atomChoi (1 : Matrix n n ℂ))) +
        2 * (√q * √(S.cutEnergy V Y)) =
        √q * (√(S.cutEnergy V (atomChoi (1 : Matrix n n ℂ))) + 2 * √(S.cutEnergy V Y)) by ring,
      mul_pow, Real.sq_sqrt hq.le, mul_div_assoc]
  rw [S.cutEnergy_add V]
  exact add_le_add (le_refl _) (le_of_mul_le_mul_left hp hq)

end Papers.LowTotalDegree.Joint
