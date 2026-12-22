module

public import Papers.LowTotalDegree.BCSHalting.ALTGreedyOverlap
public import Papers.LowTotalDegree.BCSHalting.ALTSupportedPolar
import Mathlib.Tactic

/-! ALT (4.6): move actual low-spectrum projections into the good corner
by the polar part of its restriction, keeping rank and the energy bounds. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTLowTransport

open Matrix Round ALTLowThreshold ALTGreedyOverlap ALTGreedyPotential
open ALTNormalizedCoarea ALTProjectionTrace ALTTraceCoverage ALTProjectionThreshold
open ALTSupportedPolar ALTHermitianCoarea ALTDilationFunctional ALTSpectralRankTrace
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius

variable {d k : Type} [Fintype d] [DecidableEq d] [Fintype k]
local notation "M" => Matrix d d ℂ

omit [DecidableEq d] in
theorem sandwich_mono (X : M) {A B : M} (h : A ≤ B) :
    Xᴴ * A * X ≤ Xᴴ * B * X := by
  apply Matrix.le_iff.mpr
  simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc] using
    ((Matrix.le_iff.mp h).conjTranspose_mul_mul_same X)

omit [DecidableEq d] in
theorem support_right (B P : M) (hB : IsProj B) (hP : IsProj P) (hle : P ≤ B) :
    P * B = P := by
  classical
  let T := 1 - B
  have hT : IsProj T := hB.one_sub
  have hz : B * T = 0 := by
    simp only [T, Matrix.mul_sub, Matrix.mul_one, hB.2, sub_self]
  have h₁ := sandwich_mono T hle
  rw [Matrix.mul_assoc Tᴴ B T, hz, Matrix.mul_zero, hT.1] at h₁
  have h₂ : 0 ≤ T * P * T := by
    simpa only [hT.1] using (hP.posSemidef.conjTranspose_mul_mul_same T).nonneg
  have he : (P * T)ᴴ * (P * T) = 0 := by
    rw [Matrix.conjTranspose_mul, hP.1, hT.1, ← Matrix.mul_assoc (T * P) P T,
      Matrix.mul_assoc T P P, hP.2]
    exact le_antisymm h₁ h₂
  have hPT := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    (by rw [he, Matrix.trace_zero])
  change P * (1 - B) = 0 at hPT
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hPT
  exact hPT.symm

omit [DecidableEq d] in
theorem support_left (B P : M) (hB : IsProj B) (hP : IsProj P) (hle : P ≤ B) :
    B * P = P := by
  simpa only [Matrix.conjTranspose_mul, hP.1, hB.1] using
    congrArg Matrix.conjTranspose (support_right B P hB hP hle)

theorem lowCut_compression (S : M) (hS : S.IsHermitian) (a : ℝ) :
    lowCut S a * S * lowCut S a ≤ a • lowCut S a := by
  let U := hS.eigenvectorUnitary
  let x := hS.eigenvalues
  let v : d → ℝ := fun i => lowBit a (x i)
  have hS' : S = basis U (BaseSchmidtMismatch.weight x) := hS.spectral_theorem
  have hP : lowCut S a = basis U (BaseSchmidtMismatch.weight v) := lowCut_basis S hS a
  have hV : a • basis U (BaseSchmidtMismatch.weight v) =
      basis U (a • BaseSchmidtMismatch.weight v) := by
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul]
  rw [hP, hS', ← map_mul, ← map_mul, hV, weight_mul, weight_mul, weight_smul]
  apply basis_weight_order
  intro i
  by_cases hi : x i ≤ a
  · simpa only [v, lowBit, ite_eq_left hi, one_mul, mul_one] using hi
  · simp only [v, lowBit, ite_eq_right hi, zero_mul, mul_zero, le_refl]

theorem energy_perturb [Nonempty d] [Nonempty k] (U : k → unitary M) (P Q : M) :
    normalizedEnergy U Q ≤ 2 * normalizedEnergy U P + 2 * normalizedDistSq P Q := by
  have h : ALTMatrixCoarea.energy U Q ≤
      2 * ALTMatrixCoarea.energy U P + (8 * (Fintype.card k : ℝ)) * ‖Q - P‖ ^ 2 := by
    unfold ALTMatrixCoarea.energy
    rw [Finset.mul_sum, show (8 * (Fintype.card k : ℝ)) * ‖Q - P‖ ^ 2 =
        ∑ _ : k, 8 * ‖Q - P‖ ^ 2 by simp [mul_assoc, mul_left_comm]]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    let u : M := U i
    let X := u * P - P * u
    let Y := u * (Q - P) - (Q - P) * u
    have he : u * Q - Q * u = X + Y := by
      unfold X Y
      noncomm_ring
    change ‖u * Q - Q * u‖ ^ 2 ≤ 2 * ‖X‖ ^ 2 + 8 * ‖Q - P‖ ^ 2
    have hY : ‖Y‖ ≤ 2 * ‖Q - P‖ := by
      unfold Y u
      refine (norm_sub_le _ _).trans_eq ?_
      rw [SlofstraSixRows.frobenius_unitary_mul,
        SlofstraSixRows.frobenius_mul_unitary, two_mul]
    rw [he]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hY 2
    have hAdd := ALTRectEnergy.norm_add_sq X Y
    nlinarith only [hAdd, hsq]
  unfold normalizedEnergy normalizedDistSq denom
  rw [← mul_div_assoc]
  refine (div_le_div_of_nonneg_right h (by positivity)).trans_eq ?_
  have hk' : (Fintype.card k : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hd' : (Fintype.card d : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp; ring

omit [DecidableEq d] in
theorem pull_push_projection (W B P : M) (hW : Wᴴ * W = B)
    (hP : IsProj P) (hBP : B * P = P) :
    IsProj (W * P * Wᴴ) := by
  constructor
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hP.1, Matrix.mul_assoc]
  · calc
      _ = W * (P * ((Wᴴ * W) * P)) * Wᴴ := by noncomm_ring
      _ = _ := by rw [hW, hBP, hP.2]

omit [DecidableEq d] in
theorem push_trace (W B P : M) (hW : Wᴴ * W = B) (hBP : B * P = P) :
    normalizedTrace (W * P * Wᴴ) = normalizedTrace P := by
  rw [normalizedTrace_mul_comm (W * P) Wᴴ, ← Matrix.mul_assoc, hW, hBP]

omit [DecidableEq d] in
theorem push_rank (W B P : M) (hW : Wᴴ * W = B) (hP : IsProj P) (hBP : B * P = P) :
    (W * P * Wᴴ).rank = P.rank := by
  have h := pull_push_projection W B P hW hP hBP
  apply Nat.cast_injective (R := ℝ)
  rw [rank_proj_trace _ h.1 h.2, rank_proj_trace _ hP.1 hP.2]
  unfold traceR
  rw [Matrix.trace_mul_comm (W * P) Wᴴ, ← Matrix.mul_assoc, hW, hBP]

omit [DecidableEq d] in
theorem compressed_square_lower (P C : M) (hP : IsProj P) {c : ℝ}
    (hc : 0 ≤ c) (hle : c • P ≤ C) :
    c ^ 2 • P ≤ (P * C * P) * (P * C * P) := by
  let X := P * C * P
  let D := X - c • P
  have hXP : X * P = X := by unfold X; rw [Matrix.mul_assoc (P * C), hP.2]
  have hPX : P * X = X := by
    unfold X
    rw [← Matrix.mul_assoc P (P * C), ← Matrix.mul_assoc P P, hP.2]
  have hDP : D * P = D := by simp only [D, Matrix.sub_mul, hXP, smul_mul_assoc, hP.2]
  have hPD : P * D = D := by simp only [D, Matrix.mul_sub, hPX, mul_smul_comm, hP.2]
  have hD : D.PosSemidef := by
    apply Matrix.le_iff.mp
    have h := sandwich_mono P hle
    simpa only [hP.1, mul_smul_comm, smul_mul_assoc, hP.2] using h
  apply Matrix.le_iff.mpr
  change (X * X - c ^ 2 • P).PosSemidef
  have hX : X = D + c • P := by unfold D; abel
  rw [hX]
  have hE : (D + c • P) * (D + c • P) - c ^ 2 • P = D * D + (2 * c) • D := by
    simp only [Matrix.add_mul, Matrix.mul_add, mul_smul_comm, smul_mul_assoc,
      hDP, hPD, hP.2, pow_two]
    module
  rw [hE]
  exact (by simpa only [hD.isHermitian.eq] using Matrix.posSemidef_conjTranspose_mul_self D : 
    (D * D).PosSemidef).add (hD.smul (by positivity))

theorem distance_from_compression (W B C P : M) (hW : Wᴴ * W = B)
    (hB : IsProj B) (hP : IsProj P) (hPB : P ≤ B)
    (hC : C.IsHermitian) (hWC : B * W = C) (c : ℝ)
    (hc : 0 ≤ c) (hle : c • B ≤ C) :
    normalizedDistSq P (W * P * Wᴴ) ≤ 2 * (1 - c ^ 2) * normalizedTrace P := by
  have hBP := support_left B P hB hP hPB
  have hPBr := support_right B P hB hP hPB
  let Q := W * P * Wᴴ
  have hQ : IsProj Q := pull_push_projection W B P hW hP hBP
  have hQt : normalizedTrace Q = normalizedTrace P := push_trace W B P hW hBP
  let X := P * C * P
  have hX : P * W * P = X := by
    unfold X
    rw [← hWC, ← Matrix.mul_assoc P B W, hPBr]
  have hXh : Xᴴ = X := by
    unfold X
    simp only [Matrix.conjTranspose_mul, hP.1, hC.eq, Matrix.mul_assoc]
  have hTr : normalizedTrace (P * Q) = normalizedTrace (X * X) := by
    calc
      _ = normalizedTrace ((P * W * P)ᴴ * (P * W * P)) := by
        simp only [Matrix.conjTranspose_mul, hP.1]
        have h₁ : P * Q = (P * W) * (P * Wᴴ) := by unfold Q; noncomm_ring
        rw [h₁, normalizedTrace_mul_comm (P * W)]
        have h₂ : (P * (Wᴴ * P)) * (P * W * P) = ((P * Wᴴ) * (P * W)) * P := by
          calc
            _ = (P * Wᴴ) * ((P * P) * W) * P := by noncomm_ring
            _ = _ := by rw [hP.2]
        rw [h₂, normalizedTrace_mul_comm ((P * Wᴴ) * (P * W)),
          ← Matrix.mul_assoc P (P * Wᴴ), ← Matrix.mul_assoc P P, hP.2]
      _ = _ := by rw [hX, hXh]
  have ht : c ^ 2 * normalizedTrace P ≤ normalizedTrace (X * X) := by
    rw [← normalizedTrace_smul]
    apply trace_order
    apply compressed_square_lower P C hP hc
    exact (smul_le_smul_of_nonneg_left hPB hc).trans hle
  rw [normalizedDist_identity P Q hP hQ, hQt, hTr]
  linarith only [ht]

theorem exists_low_polar (R S : M) (hR : IsProj R) (hS : S.PosSemidef)
    (hRS : 1 - R ≤ S) (a : ℝ) (ha : 0 ≤ a) (ha' : a < 1) :
    let B := lowCut S a
    ∃ W C : M, Wᴴ * W = B ∧ W * B = W ∧ R * W = W ∧
      C.PosSemidef ∧ B * W = C ∧ √(1 - a) • B ≤ C := by
  let B := lowCut S a
  let A := R * B
  let c := √(1 - a)
  have hB : IsProj B := lowCut_isProj S hS.isHermitian a
  have hc : 0 < c := Real.sqrt_pos.2 (sub_pos.mpr ha')
  have hc₂ : c ^ 2 = 1 - a := Real.sq_sqrt (by linarith)
  have hAB : A * B = A := by unfold A; rw [Matrix.mul_assoc, hB.2]
  have hA : Aᴴ * A = B * R * B := by
    unfold A
    rw [Matrix.conjTranspose_mul, hR.1, hB.1, ← Matrix.mul_assoc,
      Matrix.mul_assoc B R R, hR.2]
  have hbound : c ^ 2 • B ≤ Aᴴ * A := by
    have hle : B * (1 - R) * B ≤ a • B := by
      have h := sandwich_mono B hRS
      rw [hB.1] at h
      exact h.trans (lowCut_compression S hS.isHermitian a)
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hB.2] at hle
    rw [hA, hc₂, sub_smul, one_smul, sub_le_comm]
    exact hle
  have hGram : IsUnit (ALTStretchProjection.gram B A) := by
    apply Matrix.PosDef.isUnit
    have hp : (Aᴴ * A - c ^ 2 • B).PosSemidef := Matrix.le_iff.mp hbound
    have hba : ((1 - c ^ 2) • (1 - B)).PosSemidef :=
      hB.one_sub.posSemidef.smul (by rw [hc₂]; linarith)
    have he : ALTStretchProjection.gram B A =
        c ^ 2 • (1 : M) + ((Aᴴ * A - c ^ 2 • B) + (1 - c ^ 2) • (1 - B)) := by
      unfold ALTStretchProjection.gram
      module
    rw [he]
    exact (Matrix.PosDef.one.smul (pow_pos hc _)).add_posSemidef (hp.add hba)
  obtain ⟨W, C, hWB, hW, hC, hBC, hWC, hcB, hRng⟩ :=
    exists_supported_polar A B hB hAB hGram c hc hbound
  have hrA : R * A = A := by unfold A; rw [← Matrix.mul_assoc, hR.2]
  have hrW : R * W = W := by
    have hh : R * (W * Wᴴ) = (W * Wᴴ) := by
      rw [hRng, ALTStretchProjection.rangeProjection,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, hrA]
    calc
      _ = (R * (W * Wᴴ)) * W := by rw [Matrix.mul_assoc, Matrix.mul_assoc W, hWB, hW]
      _ = _ := by rw [hh, Matrix.mul_assoc, hWB, hW]
  have hbW : B * W = C := by
    have hAdj : Aᴴ = B * R := by unfold A; rw [Matrix.conjTranspose_mul, hB.1, hR.1]
    calc
      B * W = Aᴴ * W := by rw [hAdj, Matrix.mul_assoc, hrW]
      _ = C := by rw [← hWC, Matrix.conjTranspose_mul, hC.isHermitian.eq, Matrix.mul_assoc,
        hWB, show C * B = C from by
          simpa only [Matrix.conjTranspose_mul, hC.isHermitian.eq, hB.1] using
            congrArg Matrix.conjTranspose hBC]
  exact ⟨W, C, hWB, hW, hrW, hC, hbW, hcB⟩

theorem transported_low_cut [Nonempty d] [Nonempty k] (U : k → unitary M)
    (R S : M) (hR : IsProj R) (hS : S.PosSemidef)
    (hRS : 1 - R ≤ S) (a : ℝ) (ha : 0 ≤ a) (ha' : a < 1) :
    let B := lowCut S a
    ∃ W : M, Wᴴ * W = B ∧ W * B = W ∧ R * W = W ∧
      ∀ P : M, IsProj P → P ≤ B →
        normalizedDistSq P (W * P * Wᴴ) ≤ 2 * a * normalizedTrace P ∧
        normalizedEnergy U (W * P * Wᴴ) ≤
          2 * normalizedEnergy U P + 4 * a * normalizedTrace P := by
  let B := lowCut S a
  have hB : IsProj B := lowCut_isProj S hS.isHermitian a
  obtain ⟨W, C, hWB, hW, hrW, hC, hbW, hcB⟩ := exists_low_polar R S hR hS hRS a ha ha'
  refine ⟨W, hWB, hW, hrW, fun P hP hPB => ?_⟩
  have hNear := distance_from_compression W B C P hWB hB hP hPB hC.isHermitian hbW
    (√(1 - a)) (Real.sqrt_nonneg _) hcB
  rw [Real.sq_sqrt (by linarith : 0 ≤ 1 - a), sub_sub_cancel] at hNear
  refine ⟨hNear, (energy_perturb U P (W * P * Wᴴ)).trans ?_⟩
  linarith only [hNear]

end Papers.LowTotalDegree.BCSHalting.ALTLowTransport
