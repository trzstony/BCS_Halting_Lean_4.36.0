module

public import Papers.LowTotalDegree.BCSHalting.ALTGreedyCorrection
import Mathlib.Tactic

/-! Spectral clipping of a projection to the low-cut subspace in
ALT Theorem 4.3, Step 3. The cost is the actual escaping trace. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTGreedyClip

open Matrix Round ALTNormalizedCoarea ALTLowThreshold ALTGreedyMatrixChain ALTGreedyWitness
open ALTLowTransport ALTGreedyOverlap ALTProjectionTrace ALTGreedyPotential
open ALTTraceCoverage ALTSpectralRankTrace ALTDilationFunctional ALTHermitianCoarea
open BaseSchmidtMismatch ALTSpectralCutOrder
open scoped MatrixOrder ComplexOrder

variable {d k : Type} [Fintype d] [DecidableEq d] [Fintype k]
local notation "M" => Matrix d d ℂ

omit [DecidableEq d] in
theorem trace_sub (A B : M) :
    normalizedTrace (A - B) = normalizedTrace A - normalizedTrace B := by
  simp [normalizedTrace, Matrix.trace_sub, Complex.sub_re, sub_div]

omit [DecidableEq d] in
theorem trace_add (A B : M) :
    normalizedTrace (A + B) = normalizedTrace A + normalizedTrace B := by
  simp [normalizedTrace, Matrix.trace_add, Complex.add_re, add_div]

theorem cut_factor (X : M) (hX : X.IsHermitian) (s : ℝ) (hs : 0 < s) :
    ∃ D : M, spectralCut hX s = X * D := by
  let U := hX.eigenvectorUnitary
  let x := hX.eigenvalues
  let v (i : d) := posThreshold s (x i)
  let D := basis U (weight (fun i => v i / x i))
  refine ⟨D, ?_⟩
  have hX' : X = basis U (weight x) := hX.spectral_theorem
  have hH : spectralCut hX s = basis U (weight v) := by
    rw [spectralCut_cfc, hX.cfc_eq]
    rfl
  rw [hH, hX', ← map_mul, weight_mul]
  congr 2
  funext i
  by_cases hi : s ≤ x i
  · have hx := (hs.trans_le hi).ne'
    simp only [v, posThreshold, ite_eq_left hi]
    field_simp
  · simp [v, posThreshold, hi]

theorem scalar_clip (s : ℝ) :
    2 * s + posThreshold (1 / 2) s - 2 * (s * posThreshold (1 / 2) s) ≤
      (if s = 0 then 0 else 1) := by
  by_cases h : s = 0
  · simp [h, posThreshold]
    norm_num
  · by_cases h' : 1 / 2 ≤ s
    · simp only [ite_eq_right h, posThreshold, ite_eq_left h']
      linarith
    · simp only [ite_eq_right h, posThreshold, ite_eq_right h']
      by_contra! hlt
      apply h'
      linarith

theorem clipped_projection (B Y : M) (hB : IsProj B) (hY : IsProj Y) :
    ∃ H : M, IsProj H ∧ H ≤ B ∧ H.rank ≤ Y.rank ∧
      normalizedDistSq Y H ≤ 2 * normalizedTrace ((1 - B) * Y) ∧
      normalizedTrace Y - 2 * normalizedTrace ((1 - B) * Y) ≤ normalizedTrace H := by
  let X := B * Y * B
  have hXp : X.PosSemidef := by
    simpa only [hB.1] using hY.posSemidef.conjTranspose_mul_mul_same B
  let hX := hXp.isHermitian
  let H := spectralCut hX (1 / 2)
  have hH : IsProj H := spectralCut_isProj hX (1 / 2)
  obtain ⟨D, hD⟩ := cut_factor X hX (1 / 2) (by norm_num)
  change H = X * D at hD
  have hBH : B * H = H := by
    rw [hD, ← Matrix.mul_assoc]
    have he : B * X = X := by
      unfold X
      rw [← Matrix.mul_assoc B (B * Y), ← Matrix.mul_assoc B B, hB.2]
    rw [he]
  have hHB : H * B = H := by
    simpa only [Matrix.conjTranspose_mul, hH.1, hB.1] using congrArg Matrix.conjTranspose hBH
  have hRank : X.rank ≤ Y.rank :=
    (Matrix.rank_mul_le_left (B * Y) B).trans (Matrix.rank_mul_le_right B Y)
  refine ⟨H, hH, ALTOrthogonalPieces.subprojection_le B H hB hH hBH,
    (hD ▸ Matrix.rank_mul_le_left X D).trans hRank, ?_⟩
  let U := hX.eigenvectorUnitary
  let x := hX.eigenvalues
  let v (i : d) := posThreshold (1 / 2) (x i)
  let G := basis U (weight (supportBit x))
  have hX' : X = basis U (weight x) := hX.spectral_theorem
  have hH' : H = basis U (weight v) := by
    unfold H
    rw [spectralCut_cfc, hX.cfc_eq]
    rfl
  have hsmul (a : ℝ) (v : d → ℝ) :
      a • basis U (weight v) = basis U (weight (fun i => a * v i)) := by
    rw [← weight_smul]
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul]
  have hEst : (2 : ℝ) • X + H - (2 : ℝ) • (X * H) ≤ G := by
    rw [hX', hH', ← map_mul, weight_mul, hsmul, hsmul, ← map_add, ← map_sub,
      weight_add, weight_sub]
    apply basis_weight_order
    intro i
    exact scalar_clip (x i)
  have hG : traceR G = (X.rank : ℝ) := by
    rw [show G = basis U (weight (supportBit x)) from rfl, traceR_basis, traceR_weight,
      supportBit_sum, hX', basis_rank]
  have hGY : normalizedTrace G ≤ normalizedTrace Y := by
    change traceR G / Fintype.card d ≤ traceR Y / Fintype.card d
    rw [hG, ← rank_proj_trace Y hY.1 hY.2]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hRank) (by positivity)
  let t := normalizedTrace ((1 - B) * Y)
  have hXT : normalizedTrace X = normalizedTrace Y - t := by
    unfold X t
    rw [normalizedTrace_mul_comm (B * Y), ← Matrix.mul_assoc B B, hB.2, Matrix.sub_mul,
      Matrix.one_mul, trace_sub]
    ring
  have hXH : normalizedTrace (X * H) = normalizedTrace (Y * H) := by
    unfold X
    rw [Matrix.mul_assoc (B * Y), hBH, normalizedTrace_mul_comm (B * Y) H,
      ← Matrix.mul_assoc H B Y, hHB, normalizedTrace_mul_comm]
  have htr := (trace_order hEst).trans hGY
  rw [trace_sub, trace_add, normalizedTrace_smul, normalizedTrace_smul, hXT, hXH] at htr
  have hd : normalizedDistSq Y H ≤ 2 * t := by
    rw [normalizedDist_identity Y H hY hH]
    linarith only [htr]
  refine ⟨hd, ?_⟩
  rw [normalizedDist_identity Y H hY hH] at hd
  have hYH := trace_mul_mono H Y 1 hH.posSemidef hY.le_one
  rw [Matrix.mul_one, normalizedTrace_mul_comm H Y] at hYH
  linarith only [hd, hYH]

theorem escaped_trace_nonneg (B Y : M) (hB : IsProj B) (hY : IsProj Y) :
    0 ≤ normalizedTrace ((1 - B) * Y) := by
  have h := trace_mul_mono Y 0 (1 - B) hY.posSemidef hB.one_sub.posSemidef.nonneg
  simpa only [Matrix.mul_zero, normalizedTrace, Matrix.trace_zero, Complex.zero_re, zero_div,
    Matrix.trace_mul_comm Y (1 - B)] using h

theorem clipped_expansion [Nonempty d] [Nonempty k] (U : k → unitary M) (R S F P Y : M)
    (hS : S.PosSemidef) (κ : ℝ) (hκ : 0 ≤ κ) (hκ' : κ ≤ 1)
    (hStep : Eligible U R κ S F P) (hY : IsProj Y) (hYr : Y.rank < P.rank) :
    (κ / 512) * normalizedTrace Y -
        3 * normalizedTrace ((1 - lowCut S (κ / 512)) * Y) ≤ normalizedEnergy U Y := by
  let B := lowCut S (κ / 512)
  have hB : IsProj B := lowCut_isProj S hS.isHermitian _
  obtain ⟨H, hH, hHB, hHr, hDist, hTr⟩ := clipped_projection B Y hB hY
  let t := normalizedTrace ((1 - B) * Y)
  have ht0 : 0 ≤ t := escaped_trace_nonneg B Y hB hY
  have hEl := earlier_cut_expansion U R S F P hS κ hStep H hH hHB (hHr.trans_lt hYr)
  have hEu : normalizedEnergy U H ≤ 2 * normalizedEnergy U Y + 2 * normalizedDistSq Y H :=
    energy_perturb U Y H
  have hTl := mul_le_mul_of_nonneg_left hTr (by positivity : 0 ≤ κ / 256)
  have htK : (κ / 256) * t ≤ t := by
    exact (mul_le_mul_of_nonneg_right (show κ / 256 ≤ 1 by linarith) ht0).trans_eq (one_mul t)
  change (κ / 512) * normalizedTrace Y - 3 * t ≤ normalizedEnergy U Y
  change normalizedDistSq Y H ≤ 2 * t at hDist
  change (κ / 256) * (normalizedTrace Y - 2 * t) ≤
    (κ / 256) * normalizedTrace H at hTl
  linarith only [hEl, hEu, hDist, hTl, htK]

theorem transported_small_expansion [Nonempty d] [Nonempty k] (U : k → unitary M)
    (R S F P V Q : M) (hS : S.PosSemidef) (κ α : ℝ) (hκ : 0 ≤ κ) (hκ' : κ ≤ 1)
    (hW : Witness U κ α S F P) (hStep : Eligible U R κ S F P)
    (hV : IsProj (Vᴴ * V)) (hVr : (Vᴴ * V).rank ≤ F.rank)
    (hQ : IsProj Q) (hQV : Q ≤ Vᴴ * V) (hQr : 2 * Q.rank ≤ (Vᴴ * V).rank) :
    (κ / 512) * normalizedTrace Q -
        3 * normalizedTrace ((1 - lowCut S (κ / 512)) * (V * Vᴴ)) ≤
      normalizedEnergy U (V * Q * Vᴴ) := by
  have hVS : V * (Vᴴ * V) = V := ALTPartitionRound.mul_source_rect _ V hV rfl
  have hVV := target_projection rfl hVS
  have hVQ := support_left (Vᴴ * V) Q hV hQ hQV
  let Y := V * Q * Vᴴ
  have hY : IsProj Y := pull_push_projection V (Vᴴ * V) Q rfl hQ hVQ
  have hYr : Y.rank = Q.rank := push_rank V (Vᴴ * V) Q rfl hQ hVQ
  have hYt : normalizedTrace Y = normalizedTrace Q := push_trace V (Vᴴ * V) Q rfl hVQ
  have hYP : Y ≤ V * Vᴴ := by
    apply ALTOrthogonalPieces.subprojection_le _ _ hVV hY
    calc
      _ = V * ((Vᴴ * V) * Q) * Vᴴ := by unfold Y; noncomm_ring
      _ = _ := by rw [hVQ]
  have hfr := improved_rank_lt U R S F P κ α hW hStep
  have hYr' : Y.rank < P.rank := by omega
  have he := clipped_expansion U R S F P Y hS κ hκ hκ' hStep hY hYr'
  rw [hYt] at he
  let B := lowCut S (κ / 512)
  have hB : IsProj B := lowCut_isProj S hS.isHermitian _
  have ht := trace_mul_mono (1 - B) Y _ hB.one_sub.posSemidef hYP
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left ht (by norm_num)) _).trans he


theorem complement_low_cut (S : M) (hS : S.IsHermitian) (a : ℝ) (ha : 0 < a) :
    1 - lowCut S a ≤ a⁻¹ ^ 2 • (S * S) := by
  let U := hS.eigenvectorUnitary
  let x := hS.eigenvalues
  let v (i : d) := lowBit a (x i)
  have hS' : S = basis U (weight x) := hS.spectral_theorem
  have hB : lowCut S a = basis U (weight v) := lowCut_basis S hS a
  have hOne : (1 : M) = basis U (weight (fun _ => 1)) := by rw [weight_one, map_one]
  have hScale : a⁻¹ ^ 2 • basis U (weight (fun i => x i * x i)) =
      basis U (a⁻¹ ^ 2 • weight (fun i => x i * x i)) := by
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul]
  rw [hB, hOne, hS', ← map_sub, ← map_mul, weight_mul, hScale, weight_smul, weight_sub]
  apply basis_weight_order
  intro i
  by_cases h : x i ≤ a
  · simp only [Pi.sub_apply, v, lowBit, ite_eq_left h, sub_self]
    rw [← pow_two]
    positivity
  · simp only [Pi.sub_apply, v, lowBit, ite_eq_right h, sub_zero]
    have hr : 1 ≤ a⁻¹ * x i := by
      simpa only [inv_mul_cancel₀ ha.ne'] using
        mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge h)) (inv_nonneg.mpr ha.le)
    have hs := pow_le_pow_left₀ (by norm_num : 0 ≤ (1 : ℝ)) hr 2
    simpa only [one_pow, mul_pow, pow_two (x i)] using hs

theorem corrected_escape_sum [Nonempty d] [Nonempty k] (U : k → unitary M) (R : M)
    (κ α η : ℝ) (m : ℕ) (hκ : 0 < κ)
    (K : ALTGreedyCorrection.CorrectedFamily U R κ α η m) :
    (∑ i, normalizedTrace ((1 - lowCut (K.states i.val).val (κ / 512)) *
        (K.partialIsometries i * (K.partialIsometries i)ᴴ))) ≤ (κ / 512)⁻¹ ^ 2 * (3 * η) := by
  have hCmp (i : Fin m) := complement_low_cut (K.states i.val).val
    (K.states i.val).property.isHermitian (κ / 512) (by positivity)
  have hEach (i : Fin m) :
      normalizedTrace ((1 - lowCut (K.states i.val).val (κ / 512)) *
          (K.partialIsometries i * (K.partialIsometries i)ᴴ)) ≤
        (κ / 512)⁻¹ ^ 2 * normalizedTrace ((K.states i.val).val * (K.states i.val).val *
            (K.partialIsometries i * (K.partialIsometries i)ᴴ)) := by
    let Y := K.partialIsometries i * (K.partialIsometries i)ᴴ
    have hY : IsProj Y := (K.projections i).2
    let S := (K.states i.val).val
    let c := (κ / 512)⁻¹ ^ 2
    change normalizedTrace ((1 - lowCut S (κ / 512)) * Y) ≤ c * normalizedTrace (S * S * Y)
    calc
      _ = normalizedTrace (Y * (1 - lowCut S (κ / 512))) := normalizedTrace_mul_comm _ Y
      _ ≤ normalizedTrace (Y * (c • (S * S))) :=
        trace_mul_mono Y _ _ hY.posSemidef (hCmp i)
      _ = _ := by rw [mul_smul_comm, normalizedTrace_smul, normalizedTrace_mul_comm Y (S * S)]
  refine (Finset.sum_le_sum fun i _ => hEach i).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left K.precoverage (sq_nonneg _)

theorem corrected_small_expansion [Nonempty d] [Nonempty k] (U : k → unitary M) (R : M)
    (κ α η : ℝ) (m : ℕ) (hκ : 0 ≤ κ) (hκ' : κ ≤ 1)
    (K : ALTGreedyCorrection.CorrectedFamily U R κ α η m) (i : Fin m) (Q : M)
    (hQ : IsProj Q) (hQV : Q ≤ (K.partialIsometries i)ᴴ * K.partialIsometries i)
    (hQr : 2 * Q.rank ≤ ((K.partialIsometries i)ᴴ * K.partialIsometries i).rank) :
    (κ / 512) * normalizedTrace Q -
        3 * normalizedTrace ((1 - lowCut (K.states i.val).val (κ / 512)) *
          (K.partialIsometries i * (K.partialIsometries i)ᴴ)) ≤
      normalizedEnergy U (K.partialIsometries i * Q * (K.partialIsometries i)ᴴ) :=
  transported_small_expansion U R _ _ _ _ Q (K.states i.val).property κ α hκ hκ'
    (K.steps i).2.1 (K.steps i).2.2 (K.projections i).1 (K.ranks i) hQ hQV hQr


end Papers.LowTotalDegree.BCSHalting.ALTGreedyClip
