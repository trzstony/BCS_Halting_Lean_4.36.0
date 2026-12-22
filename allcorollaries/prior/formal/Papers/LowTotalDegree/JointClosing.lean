module

public import Papers.LowTotalDegree.CheckOverlap
public import Papers.LowTotalDegree.StabilitySquare
public import Papers.LowTotalDegree.Closing
import Mathlib.Tactic

/-!
# Applying two-copy stability to iterated agreement checks

This lemma packages the last contradiction in section 5 of
`revised/label-free-final.tex`. In particular, Choi positivity, preservation of the real
structure, and the repeated product-overlap bound are proved here, not assumed as scalar
hypotheses. Establishing the marginal and restoration premises for the particular spectral
cut is a separate step.
-/

@[expose] public section

namespace Papers.LowTotalDegree.Joint

open Matrix Finset Choi ChoiMap
open scoped ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

variable {n I : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype I]

local notation "CM" => Matrix (n × n) (n × n) ℂ

/-- The rescaled, iterated check used as the linear map in the stability comparison. -/
noncomputable def iteratedCheck (w : I → ℝ) (Z : I → Matrix n n ℂ) :
    ℕ → CM →ₗ[ℝ] CM
  | 0 => LinearMap.id
  | k + 1 => (agreementCheck w Z).comp (iteratedCheck w Z k)

lemma iteratedCheck_apply (w : I → ℝ) (Z : I → Matrix n n ℂ) (k : ℕ) (C : CM) :
    iteratedCheck w Z k C = (agreementCheck w Z)^[k] C := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change agreementCheck w Z (iteratedCheck w Z k C) = _
    rw [ih]

lemma iteratedCheck_sa (w : I → ℝ) {Z : I → Matrix n n ℂ}
    (hZ : ∀ i, (Z i).IsHermitian) (k : ℕ) {C : CM} (hC : IsSA C) :
    IsSA (iteratedCheck w Z k C) := by
  induction k with
  | zero => exact hC
  | succ k ih =>
    change IsSA (agreementCheck w Z (iteratedCheck w Z k C))
    exact agreementCheck_sa ih w hZ

/-- The Choi matrix of the averaged conjugation `𝒟` by the compressed projections. -/
noncomputable def averageCheckMap (w : I → ℝ) (Z : I → Matrix n n ℂ) : CM :=
  ∑ i, (w i : ℂ) • atomChoi (Z i)

lemma ofChoi_averageCheckMap (w : I → ℝ) {Z : I → Matrix n n ℂ}
    (hZ : ∀ i, (Z i).IsHermitian) (X : Matrix n n ℂ) :
    ofChoi (averageCheckMap w Z) X = ∑ i, (w i : ℂ) • (Z i * X * Z i) := by
  rw [averageCheckMap, ofChoi_sum, LinearMap.sum_apply]
  exact sum_congr rfl fun i _ => by
    rw [ofChoi_smul, LinearMap.smul_apply, atomChoi, ofChoi_vec, (hZ i).eq]

lemma averageCheckMap_pos {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (Z : I → Matrix n n ℂ) :
    (averageCheckMap w Z).PosSemidef :=
  posSemidef_sum _ fun i _ => by
    simpa only [rsmul] using (atomChoi_psd (Z i)).smul (hw i)

lemma averageCheckMap_sa (w : I → ℝ) {Z : I → Matrix n n ℂ}
    (hZ : ∀ i, (Z i).IsHermitian) : IsSA (averageCheckMap w Z) :=
  isSA_sum _ fun i _ => (atomChoi_isSA (hZ i)).smul _

/-- The marginal after `k` checks is dominated by `𝒟^k` applied to the input marginal. -/
theorem iteratedCheck_marginal {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    {Z : I → Matrix n n ℂ} (hZ : ∀ i, (Z i).IsHermitian)
    (hZsq : ∀ i, (1 - Z i * Z i).PosSemidef)
    {C : CM} (hC : C.PosSemidef) (k : ℕ) :
    (((ofChoi (averageCheckMap w Z))^[k]) (ofChoi C 1) -
      ofChoi (iteratedCheck w Z k C) 1).PosSemidef := by
  have hpos (j : ℕ) : (iteratedCheck w Z j C).PosSemidef := by
    induction j with
    | zero => exact hC
    | succ j ih => exact agreementCheck_pos ih hw Z
  induction k with
  | zero =>
    simpa only [Function.iterate_zero_apply, iteratedCheck, LinearMap.id_apply, sub_self] using
      (PosSemidef.zero : (0 : Matrix n n ℂ).PosSemidef)
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h₀ := isPositiveMap_ofChoi (averageCheckMap_pos hw Z) _ ih
    have h₁ := agreementCheck_marginal hw hZ hZsq (hpos k)
    rw [map_sub] at h₀
    rw [← ofChoi_averageCheckMap w hZ] at h₁
    have h := h₀.add h₁
    rw [sub_add_sub_cancel] at h
    exact h

/-- In the source's closing comparison, the restoration and marginal properties are incompatible
with the survival bound of the compressed check. -/
theorem iteratedCheck_contradiction {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    {Z : I → Matrix n n ℂ} (hZ : ∀ i, (Z i).IsHermitian)
    {c : ℝ} (hc : c ≤ 4) (r : ℕ) (hr : 8 ≤ (r : ℝ) * c / 4)
    (hSurvival : ∀ u v : n → ℂ, nsq u = 1 → nsq v = 1 →
      ∑ i, w i * nsq (Z i *ᵥ u) * nsq (Z i *ᵥ v) ≤ 1 - c / 4)
    {S : CM} (hS : S.PosSemidef) (hSA : IsSA S) (hS1 : Adm S)
    {K : Set CM} (hne : K.Nonempty) (hconv : Convex ℝ K) (hK : KHyp K)
    (hMarg : ∀ C : CM, C.PosSemidef →
      (ofChoi (comp S S) (ofChoi C 1) -
        ofChoi (((1 - 1 / 128 : ℝ) • iteratedCheck w Z r) C) 1).PosSemidef)
    (hRestore : ∀ Φ ∈ K,
      let Y := ((1 - 1 / 128 : ℝ) • iteratedCheck w Z r) (comp (comp Φ (comp S S)) Φ)
      11 / 12 ≤ mass Y ∧ ∃ V ∈ closure K, (V - Y).PosSemidef) :
    False := by
  let L := (1 - 1 / 128 : ℝ) • iteratedCheck w Z r
  have h0 : 0 ≤ 1 - c / 4 := by linarith
  have hi {C : CM} (hC : C.PosSemidef) :
      (iteratedCheck w Z r C).PosSemidef ∧ Nc (iteratedCheck w Z r C) ≤
        (1 - c / 4) ^ r * Nc C := by
    rw [iteratedCheck_apply]
    exact agreementCheck_iterate_overlap hw hZ h0 hSurvival hC r
  have hcoeff : (0 : ℝ) < 1 - 1 / 128 := by norm_num
  have hL (C : CM) (hC : C.PosSemidef) : (L C).PosSemidef :=
    psd_real_smul (hi hC).1 hcoeff.le
  have hLsa (C : CM) (_ : C.PosSemidef) (hC : IsSA C) : IsSA (L C) :=
    isSA_real_smul (iteratedCheck_sa w hZ r hC) _
  obtain ⟨C, hC, -, -, hneC, hcomp⟩ :=
    stability_square hS hSA hS1 L hL hLsa hMarg hne hconv hK hRestore
  have hNc := Nc_nonneg hC
  have hUpper : Nc (L C) ≤ Real.exp (-8) * Nc C := by
    change Nc ((1 - 1 / 128 : ℝ) • iteratedCheck w Z r C) ≤ _
    rw [real_smul_eq', Nc_smul hcoeff]
    calc
      _ ≤ (1 - 1 / 128) * ((1 - c / 4) ^ r * Nc C) :=
        mul_le_mul_of_nonneg_left (hi hC).2 hcoeff.le
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (overlap_factor_le hc hr).1 hNc
  exact hneC (eq_zero_of_Nc_le_zero hC (contradiction hcomp hUpper))

/-- Iteration of a Choi map under composition. -/
noncomputable def compPow (D : CM) : ℕ → CM
  | 0 => atomChoi (1 : Matrix n n ℂ)
  | k + 1 => comp D (compPow D k)

lemma ofChoi_compPow (D : CM) (k : ℕ) (X : Matrix n n ℂ) :
    ofChoi (compPow D k) X = (ofChoi D)^[k] X := by
  induction k with
  | zero => simp [compPow, atomChoi, ofChoi_vec]
  | succ k ih =>
    rw [compPow, ofChoi_comp, LinearMap.comp_apply, Function.iterate_succ_apply', ih]

lemma compPow_add (D : CM) (k j : ℕ) :
    compPow D (k + j) = comp (compPow D k) (compPow D j) := by
  apply ofChoi_injective
  ext X : 1
  simp only [ofChoi_comp, LinearMap.comp_apply, ofChoi_compPow, Function.iterate_add_apply]

lemma compPow_pos {D : CM} (hD : D.PosSemidef) (k : ℕ) : (compPow D k).PosSemidef := by
  induction k with
  | zero => exact atomChoi_psd _
  | succ k ih => exact comp_posSemidef hD ih

lemma compPow_sa {D : CM} (hD : IsSA D) (k : ℕ) : IsSA (compPow D k) := by
  induction k with
  | zero => exact atomChoi_isSA isHermitian_one
  | succ k ih =>
    have hOne : compPow D 1 = D := by
      apply ofChoi_injective
      ext X : 1
      simp only [ofChoi_compPow, Function.iterate_one]
    have hc : comp (compPow D k) D = comp D (compPow D k) := by
      calc
        _ = compPow D (k + 1) := by rw [compPow_add, hOne]
        _ = comp D (compPow D k) := rfl
    change conjSwap (comp D (compPow D k)) = comp D (compPow D k)
    exact (hD.comp ih).trans hc

lemma comp_adm {C D : CM} (hp : C.PosSemidef) (hC : Adm C) (hD : Adm D) : Adm (comp C D) := by
  have h := hC.add (isPositiveMap_ofChoi hp _ hD)
  rw [map_sub, sub_add_sub_cancel] at h
  simpa only [Adm, ofChoi_comp, LinearMap.comp_apply] using h

lemma compPow_adm {D : CM} (hD : D.PosSemidef) (hD₁ : Adm D) (k : ℕ) :
    Adm (compPow D k) := by
  induction k with
  | zero =>
    unfold Adm
    simpa [compPow, atomChoi, ofChoi_vec] using (PosSemidef.zero : (0 : Matrix n n ℂ).PosSemidef)
  | succ k ih => exact comp_adm hD hD₁ ih

set_option maxHeartbeats 400000 in
-- The real-scalar and complex-scalar actions both occur in this matrix-order calculation.
/-- The closing comparison with the particular intervening map `𝒟^(2k)`. The marginal bound
is derived from the actual iterated check. Only the restoration and survival estimates remain
as input to this comparison. -/
theorem check_comparison {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    {Z : I → Matrix n n ℂ} (hZ : ∀ i, (Z i).IsHermitian)
    (hZsq : ∀ i, (1 - Z i * Z i).PosSemidef) (hD₁ : Adm (averageCheckMap w Z))
    {c : ℝ} (hc : c ≤ 4) (k : ℕ) (hr : 8 ≤ ((k + k : ℕ) : ℝ) * c / 4)
    (hSurvival : ∀ u v : n → ℂ, nsq u = 1 → nsq v = 1 →
      ∑ i, w i * nsq (Z i *ᵥ u) * nsq (Z i *ᵥ v) ≤ 1 - c / 4)
    {K : Set CM} (hne : K.Nonempty) (hconv : Convex ℝ K) (hK : KHyp K)
    (hRestore : ∀ Φ ∈ K,
      let T := compPow (averageCheckMap w Z) (k + k)
      let Y := ((1 - 1 / 128 : ℝ) • iteratedCheck w Z (k + k)) (comp (comp Φ T) Φ)
      11 / 12 ≤ mass Y ∧ ∃ V ∈ closure K, (V - Y).PosSemidef) :
    False := by
  let D := averageCheckMap w Z
  let S := compPow D k
  have hD : D.PosSemidef := averageCheckMap_pos hw Z
  have hSq : comp S S = compPow D (k + k) := (compPow_add D k k).symm
  refine iteratedCheck_contradiction (S := S) (K := K) hw hZ hc (k + k) hr hSurvival
    (compPow_pos hD k)
    (compPow_sa (averageCheckMap_sa w hZ) k) (compPow_adm hD hD₁ k) hne hconv hK ?_ ?_
  · intro C hC
    have hm := iteratedCheck_marginal hw hZ hZsq hC (k + k)
    rw [← ofChoi_compPow, ← hSq] at hm
    have hp (j : ℕ) : (iteratedCheck w Z j C).PosSemidef := by
      induction j with
      | zero => exact hC
      | succ j ih => exact agreementCheck_pos ih hw Z
    have hAdd :=
      (isPositiveMap_ofChoi (hp (k + k)) 1 PosSemidef.one).smul (show (0 : ℝ) ≤ 1 / 128 by norm_num)
    have he (A B : Matrix n n ℂ) :
        A - ((1 - 1 / 128 : ℝ) : ℂ) • B = A - B + (1 / 128 : ℝ) • B := by
      rw [rsmul (1 / 128) B]
      push_cast
      module
    rw [LinearMap.smul_apply, rsmul, ofChoi_smul, LinearMap.smul_apply, he]
    exact hm.add hAdd
  · intro Φ hΦ
    rw [hSq]
    exact hRestore Φ hΦ

end Papers.LowTotalDegree.Joint
