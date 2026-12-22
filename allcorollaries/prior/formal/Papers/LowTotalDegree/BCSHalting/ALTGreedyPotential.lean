module

public import Papers.LowTotalDegree.BCSHalting.ALTStoppedCoverage
public import Papers.LowTotalDegree.BCSHalting.ALTGreedyBudget
import Mathlib.Tactic

/-! The quantitative resolvent potential increase of the actual ALT
matrix greedy step, including its finite rank-dependent fuel. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTGreedyPotential

open Matrix Round ALTPositiveResolventSteps ALTResolventOverlap ALTResolventCoverage
open ALTTraceCoverage ALTSpectralRankTrace ALTLowThreshold ALTNormalizedCoarea ALTHermitianCoarea
open scoped MatrixOrder ComplexOrder

variable {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]

local notation "M" => Matrix d d ℂ
local notation "rslv" => ALTPositiveResolventSteps.resolvent

def scaledResolvent (S : M) : M := (1 / 4 : ℝ) • rslv (1 / 4) S

def potential (S : M) : ℝ := normalizedTrace (1 - scaledResolvent S)

omit [Nonempty d] [DecidableEq d] in
theorem trace_mul_mono (P A B : M) (hP : P.PosSemidef) (hle : A ≤ B) :
    normalizedTrace (P * A) ≤ normalizedTrace (P * B) :=
  div_le_div_of_nonneg_right (traceR_left_mono _ _ _ hP hle) (by positivity)

omit [Nonempty d] [DecidableEq d] in
theorem trace_order {A B : M} (hle : A ≤ B) : normalizedTrace A ≤ normalizedTrace B :=
  div_le_div_of_nonneg_right (trace_mono_real hle) (by positivity)

omit [Nonempty d] [DecidableEq d] in
theorem normalizedTrace_smul (r : ℝ) (S : M) :
    normalizedTrace (r • S) = r * normalizedTrace S := by
  simp [normalizedTrace, Matrix.trace_smul, mul_div_assoc]

theorem potential_box (S : M) (hS : S.PosSemidef) : potential S ∈ Set.Icc (0 : ℝ) 1 := by
  have hR : 0 ≤ scaledResolvent S := smul_nonneg (by norm_num)
    (resolvent_nonneg _ (by norm_num) _ hS)
  have hTop := resolvent_antitone (1 / 4) (by norm_num) 0 S .zero hS hS.nonneg
  have hOne : scaledResolvent S ≤ 1 := by
    unfold scaledResolvent
    refine (smul_le_smul_of_nonneg_left hTop (by norm_num)).trans_eq ?_
    rw [resolvent_zero _ (by norm_num), smul_smul]
    norm_num
  have hNorm : normalizedTrace (1 : M) = 1 := by
    have hd : 0 < (Fintype.card d : ℝ) := by exact_mod_cast Fintype.card_pos
    simp [normalizedTrace, hd.ne']
  constructor
  · simpa only [potential, normalizedTrace, Matrix.trace_zero, Complex.zero_re, zero_div] using
      trace_order (sub_nonneg.mpr hOne)
  · exact (trace_order (sub_le_self _ hR)).trans_eq hNorm

omit [Nonempty d] in
theorem relative_inverse_lower (S F : M) (hS : S.PosSemidef) (hF : IsProj F) :
    (1 / 5 : ℝ) • (1 : M) ≤ Ring.inverse (1 + F * rslv (1 / 4) S * F) := by
  let R := rslv (1 / 4) S
  have hR : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp
    (resolvent_nonneg _ (by norm_num) _ hS)
  have hR' : R ≤ (4 : ℝ) • (1 : M) := by
    have h := resolvent_antitone (1 / 4) (by norm_num) 0 S .zero hS hS.nonneg
    rw [resolvent_zero _ (by norm_num)] at h
    norm_num at h
    exact h
  have hPos : (F * R * F).PosSemidef := by
    simpa only [hF.1] using hR.conjTranspose_mul_mul_same F
  have hUp : F * R * F ≤ (4 : ℝ) • F := by
    have h := (Matrix.le_iff.mp hR').conjTranspose_mul_mul_same F
    apply Matrix.le_iff.mpr
    simpa only [hF.1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, mul_smul_comm,
      smul_mul_assoc, hF.2] using h
  have hUp' : F * R * F ≤ (4 : ℝ) • (1 : M) :=
    hUp.trans (smul_le_smul_of_nonneg_left hF.le_one (by norm_num))
  have h4 : ((4 : ℝ) • (1 : M)).PosSemidef := Matrix.PosSemidef.one.smul (by norm_num)
  have hh := resolvent_antitone 1 one_pos _ _ hPos h4 hUp'
  have hEq : rslv 1 ((4 : ℝ) • (1 : M)) = rslv 5 0 := by
    unfold ALTPositiveResolventSteps.resolvent shift
    rw [add_zero, ← add_smul]
    norm_num
  rw [hEq, resolvent_zero _ (by norm_num)] at hh
  change (1 / 5 : ℝ) • (1 : M) ≤ Ring.inverse (1 + F * R * F)
  simpa only [ALTPositiveResolventSteps.resolvent, shift, one_smul, one_div] using hh

omit [Nonempty d] in
theorem increment_quarter_lower (S F : M) (hS : S.PosSemidef) (hF : IsProj F) :
    (1 / 20 : ℝ) • (rslv (1 / 4) S * F * rslv (1 / 4) S) ≤
      increment (1 / 4) S F := by
  let R := rslv (1 / 4) S
  let C := Ring.inverse (1 + F * R * F)
  have hR := Matrix.nonneg_iff_posSemidef.mp (resolvent_nonneg (1 / 4) (by norm_num) S hS)
  have hG := (Matrix.le_iff.mp (relative_inverse_lower S F hS hF))
    |>.conjTranspose_mul_mul_same (F * R)
  have he : (F * R)ᴴ * (C - (1 / 5 : ℝ) • (1 : M)) * (F * R) =
      R * F * C * F * R - (1 / 5 : ℝ) • (R * F * R) := by
    rw [Matrix.conjTranspose_mul, hR.isHermitian.eq, hF.1, Matrix.mul_sub, Matrix.sub_mul,
      mul_smul_comm, smul_mul_assoc, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc F F R, hF.2]
  rw [he] at hG
  rw [increment_woodbury _ (by norm_num) S F hS hF.posSemidef hF.2]
  have hLe : (1 / 5 : ℝ) • (R * F * R) ≤ R * F * C * F * R := Matrix.le_iff.mpr hG
  have hh := smul_le_smul_of_nonneg_left hLe (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [smul_smul] at hh
  norm_num at hh
  exact hh

omit [Nonempty d] in
theorem resolvent_sq_low (S : M) (hS : S.PosSemidef) (κ : ℝ) (hκ : 0 ≤ κ) :
    ((1 + κ / 128)⁻¹ ^ 2) • lowCut S (κ / 512) ≤
      scaledResolvent S * scaledResolvent S := by
  unfold scaledResolvent
  rw [resolvent_spectral _ (by norm_num) _ hS, lowCut_basis S hS.isHermitian,
    ← map_mul, weight_mul]
  have he : (1 + κ / 128)⁻¹ ^ 2 •
      basis hS.isHermitian.eigenvectorUnitary
        (BaseSchmidtMismatch.weight (fun i => lowBit (κ / 512) (hS.isHermitian.eigenvalues i))) =
      basis hS.isHermitian.eigenvectorUnitary
        (BaseSchmidtMismatch.weight (fun i =>
          (1 + κ / 128)⁻¹ ^ 2 * lowBit (κ / 512) (hS.isHermitian.eigenvalues i))) := by
    rw [← weight_smul]
    let u : M := hS.isHermitian.eigenvectorUnitary
    let W : M := BaseSchmidtMismatch.weight
      (fun i => lowBit (κ / 512) (hS.isHermitian.eigenvalues i))
    let c : ℝ := (1 + κ / 128)⁻¹ ^ 2
    change c • (u * W * uᴴ) = u * (c • W) * uᴴ
    rw [mul_smul_comm, smul_mul_assoc]
  rw [he]
  apply basis_weight_order
  intro i
  let x := hS.isHermitian.eigenvalues i
  change (1 + κ / 128)⁻¹ ^ 2 * lowBit (κ / 512) x ≤
    (1 / 4) / (1 / 4 + x) * ((1 / 4) / (1 / 4 + x))
  have hx := hS.eigenvalues_nonneg i
  by_cases hb : x ≤ κ / 512
  · have hcmp : (1 + κ / 128)⁻¹ ≤ (1 / 4) / (1 / 4 + x) := by
      rw [inv_eq_one_div]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      linarith
    have hh := pow_le_pow_left₀ (by positivity) hcmp 2
    simpa only [lowBit, ite_eq_left hb, mul_one, pow_two] using hh
  · rw [lowBit, ite_eq_right hb, mul_zero]
    positivity

theorem potential_step (S F : M) (hS : S.PosSemidef) (hF : IsProj F)
    (κ : ℝ) (hκ : 0 ≤ κ) (hκ' : κ ≤ 1)
    (hOverlap : normalizedTrace (F * lowCut S (κ / 512)) ≥ normalizedTrace F / 2) :
    (3 / 8) * normalizedTrace F ≤ potential (S + F) - potential S := by
  let R := rslv (1 / 4) S
  let D := scaledResolvent S
  let a : ℝ := (1 + κ / 128)⁻¹ ^ 2
  have hSwap : normalizedTrace (R * F * R) = normalizedTrace (F * (R * R)) := by
    unfold normalizedTrace
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm R, Matrix.mul_assoc]
  have hRes : D * D = (1 / 16 : ℝ) • (R * R) := by
    unfold D scaledResolvent R
    rw [smul_mul_smul_comm]
    norm_num
  have hInc := trace_order (increment_quarter_lower S F hS hF)
  change normalizedTrace ((1 / 20 : ℝ) • (R * F * R)) ≤
    normalizedTrace (increment (1 / 4) S F) at hInc
  rw [normalizedTrace_smul, hSwap] at hInc
  have hI : (4 / 5) * normalizedTrace (F * (D * D)) ≤
      normalizedTrace (increment (1 / 4) S F) := by
    rw [hRes, mul_smul_comm, normalizedTrace_smul]
    nlinarith only [hInc]
  have hLow := trace_mul_mono F _ _ hF.posSemidef (resolvent_sq_low S hS κ hκ)
  change normalizedTrace (F * (a • lowCut S (κ / 512))) ≤
    normalizedTrace (F * (D * D)) at hLow
  rw [mul_smul_comm, normalizedTrace_smul] at hLow
  have hτ : 0 ≤ normalizedTrace F := by
    exact div_nonneg (Complex.nonneg_iff.mp hF.posSemidef.trace_nonneg).1 (by positivity)
  have ha : 0 ≤ a := sq_nonneg _
  have ha' : 15 / 16 ≤ a := by
    have hRat : (128 / 129 : ℝ) ≤ (1 + κ / 128)⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
      linarith
    exact (show (15 / 16 : ℝ) ≤ (128 / 129) ^ 2 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 128 / 129) hRat 2)
  have hp : potential (S + F) - potential S =
      normalizedTrace (increment (1 / 4) S F) := by
    unfold potential scaledResolvent increment normalizedTrace
    simp only [smul_sub, Matrix.trace_sub, Complex.sub_re, ← sub_div]
    ring
  rw [hp]
  have hMul := mul_le_mul_of_nonneg_left hOverlap ha
  have hMul' := mul_le_mul_of_nonneg_right ha' (by positivity : 0 ≤ normalizedTrace F / 2)
  linarith only [hMul, hMul', hLow, hI]

theorem step_fuel (S F P : M) (hS : S.PosSemidef) (hF : IsProj F)
    (hP : IsProj P) (hP0 : P ≠ 0)
    (κ : ℝ) (hκ : 0 ≤ κ) (hκ' : κ ≤ 1)
    (hOverlap : normalizedTrace (F * lowCut S (κ / 512)) ≥ normalizedTrace F / 2)
    (hRank : normalizedTrace P / 3 ≤ normalizedTrace F) :
    potential S + 1 / (8 * (Fintype.card d : ℝ)) ≤ potential (S + F) := by
  have hd : 0 < (Fintype.card d : ℝ) := by exact_mod_cast Fintype.card_pos
  have hpTrace : 1 ≤ (P.trace).re := ALTMaximalBadFamily.trace_ge_one ⟨hP.1, hP.2⟩ hP0
  have ht : 1 / (Fintype.card d : ℝ) ≤ normalizedTrace P :=
    div_le_div_of_nonneg_right hpTrace hd.le
  have he := potential_step S F hS hF κ hκ hκ' hOverlap
  linear_combination ((1 / 8 : ℝ) * ht) + ((3 / 8 : ℝ) * hRank) + he

end Papers.LowTotalDegree.BCSHalting.ALTGreedyPotential
