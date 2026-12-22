module

public import Papers.LowTotalDegree.BCSHalting.ALTPartitionStretch
public import Papers.LowTotalDegree.Round
import Mathlib.Tactic

/-! Same-initial-space rounding of a partial isometry onto a projection
commuting with every member of a partition. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTPartitionRound

open Matrix Round ALTPartitionStretch ALTStretchTrace ALTTraceCoverage
open scoped MatrixOrder ComplexOrder

variable {n j : Type} [Fintype n] [DecidableEq n] [Fintype j]

local notation "Mat" => Matrix n n ℂ

omit [DecidableEq n] in
theorem commute_of_compression_proj {m : Type} [Fintype m] [DecidableEq m]
    (W : Matrix n m ℂ) (hW : Wᴴ * W = 1) (E : Mat)
    (hE : IsProj E) (hP : IsProj (Wᴴ * E * W)) :
    E * (W * Wᴴ) = W * Wᴴ * E := by
  classical
  let R := W * Wᴴ
  have hR : IsProj R := isProj_of_isometry hW
  let D := (1 - R) * E * W
  have hzero : Dᴴ * D = 0 := by
    unfold D
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hE.1, hR.one_sub.1]
    calc
      _ = Wᴴ * E * ((1 - R) * (1 - R)) * E * W := by simp only [Matrix.mul_assoc]
      _ = Wᴴ * E * (1 - R) * E * W := by rw [hR.one_sub.2]
      _ = Wᴴ * (E * E) * W - Wᴴ * E * R * E * W := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = Wᴴ * E * W - (Wᴴ * E * W) * (Wᴴ * E * W) := by
        rw [hE.2]
        unfold R
        simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hP.2, sub_self]
  have hde := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    (by rw [hzero, Matrix.trace_zero])
  have hLeft : E * W = R * E * W := by
    change (1 - R) * E * W = 0 at hde
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, sub_eq_zero] at hde
    exact hde
  have hLeft' : E * R = R * E * R := by
    change E * (W * Wᴴ) = R * E * (W * Wᴴ)
    rw [← Matrix.mul_assoc E, ← Matrix.mul_assoc (R * E), hLeft]
  have hRight := congrArg Matrix.conjTranspose hLeft'
  simp only [Matrix.conjTranspose_mul, hR.1, hE.1] at hRight
  change E * R = R * E
  exact hLeft'.trans (by simpa only [Matrix.mul_assoc] using hRight.symm)

omit [DecidableEq n] in
theorem range_of_source (P Y : Mat) (hP : Yᴴ * Y = P) (hP₂ : P * P = P) :
    IsProj (Y * Yᴴ) := by
  refine ⟨by simp [Matrix.conjTranspose_mul], ?_⟩
  calc
    _ = Y * (Yᴴ * Y) * Yᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hP, mulVec_source_projection P Y hP hP₂]

theorem leakage_on_isometry {m : Type} [Fintype m] [DecidableEq m]
    (A : Matrix n m ℂ) (hA : Aᴴ * A = 1) (E : j → Mat) (hE : Partition E) :
    (∑ i, leakage (E i) (A * Aᴴ)) = (Fintype.card m : ℝ) -
      ∑ i, ((Aᴴ * E i * A) * (Aᴴ * E i * A)).trace.re := by
  unfold leakage
  rw [Finset.sum_sub_distrib]
  congr 1
  · simp only [traceR, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, hE.complete,
      Matrix.one_mul, trace_mul_conjTranspose_self hA, Complex.natCast_re]
  · apply Finset.sum_congr rfl
    intro i _
    unfold traceR
    congr 1
    rw [trace_sandwich_sq _ _ (hE.idem i)]
    have hM : E i * (A * Aᴴ * E i * (A * Aᴴ)) =
        (E i * A) * ((Aᴴ * E i * A) * Aᴴ) := by simp only [Matrix.mul_assoc]
    rw [hM, Matrix.trace_mul_comm]
    congr 1
    simp only [Matrix.mul_assoc]

omit [DecidableEq n] in
theorem mul_source_rect {m : Type} [Fintype m]
    (P : Matrix m m ℂ) (Y : Matrix n m ℂ) (hP : IsProj P) (hY : Yᴴ * Y = P) :
    Y * P = Y := by
  classical
  let B := 1 - P
  have hBP : B * P = 0 := by
    change (1 - P) * P = 0
    rw [Matrix.sub_mul, Matrix.one_mul, hP.2, sub_self]
  have hZ : (Y * B)ᴴ * (Y * B) = 0 := by
    have hbH : Bᴴ = B := hP.one_sub.1
    rw [Matrix.conjTranspose_mul, hbH]
    calc
      _ = (B * (Yᴴ * Y)) * B := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hY, hBP, Matrix.zero_mul]
  have h := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    (by rw [hZ, Matrix.trace_zero])
  change Y * (1 - P) = 0 at h
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h
  exact h.symm

theorem round_partial_isometry {m : Type} [Fintype m]
    (P : Matrix m m ℂ) (Y : Matrix n m ℂ) (hP : Yᴴ * Y = P) (hP₂ : P * P = P)
    (E : j → Mat) (hE : Partition E) :
    ∃ Z : Matrix n m ℂ, Zᴴ * Z = P ∧ (∀ i, E i * (Z * Zᴴ) = (Z * Zᴴ) * E i) ∧
      traceR ((Y - Z)ᴴ * (Y - Z)) ≤ 2 * ∑ i, leakage (E i) (Y * Yᴴ) := by
  have hPr : IsProj P :=
    ⟨(hP ▸ Matrix.posSemidef_conjTranspose_mul_self Y).isHermitian.eq, hP₂⟩
  obtain ⟨r, hr⟩ := hPr.trace_re_nat
  rcases Nat.eq_zero_or_pos r with hr0 | hrpos
  · have hP0 : P = 0 := by
      apply hPr.posSemidef.trace_eq_zero_iff.mp
      exact Complex.ext (by simp [hr, hr0]) (Round.psd_trace_im hPr.posSemidef)
    have hY0 : Y = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
      (by rw [hP, hP0, Matrix.trace_zero])
    refine ⟨0, by simp [hP0], fun i => by simp, ?_⟩
    simp [hY0, traceR, leakage]
  · obtain ⟨V, hV, hPV⟩ := hPr.exists_isometry (Fin r) (by rw [hr, Fintype.card_fin])
    have hVV : V * Vᴴ = P := by
      apply IsProj.eq_of_le_of_trace hPr (isProj_of_isometry hV)
      · rw [← Matrix.mul_assoc, hPV]
      · rw [trace_mul_conjTranspose_self hV, Fintype.card_fin]
        exact Complex.ext (by simp [hr]) (by simp [Round.psd_trace_im hPr.posSemidef])
    let A := Y * V
    have hA : Aᴴ * A = 1 := by
      unfold A
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Yᴴ, hP, hPV, hV]
    have hYP := mul_source_rect P Y hPr hP
    have hAA : A * Aᴴ = Y * Yᴴ := by
      unfold A
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc Y, ← Matrix.mul_assoc V, hVV,
        ← Matrix.mul_assoc Y, hYP]
    have hr' : 0 < (r : ℝ) := by exact_mod_cast hrpos
    let ρ : Matrix (Fin r) (Fin r) ℂ := (r : ℝ)⁻¹ • 1
    have hρ : ρ.PosSemidef := Matrix.PosSemidef.one.smul (inv_nonneg.mpr hr'.le)
    have hρtr : ρ.trace = 1 := by
      simp only [ρ, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Complex.real_smul,
        Complex.ofReal_inv, Complex.ofReal_natCast]
      exact inv_mul_cancel₀ (by exact_mod_cast hrpos.ne')
    obtain ⟨W, hW, hComp, _, hNear⟩ := round_isometry hA
      (fun i => ⟨hE.hermitian i, hE.idem i⟩) hE.complete hρ hρtr
    let Z := W * Vᴴ
    have hZ : Zᴴ * Z = P := by
      unfold Z
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hW, Matrix.one_mul, hVV]
    have hZZ : Z * Zᴴ = W * Wᴴ := by
      unfold Z
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul]
    refine ⟨Z, hZ, fun i => by rw [hZZ]; exact
      commute_of_compression_proj W hW (E i) ⟨hE.hermitian i, hE.idem i⟩ (hComp i), ?_⟩
    have hD : Y - Z = (A - W) * Vᴴ := by
      unfold A Z
      rw [Matrix.sub_mul, Matrix.mul_assoc Y, hVV, hYP]
    have hTr : traceR ((Y - Z)ᴴ * (Y - Z)) = traceR ((A - W) * (A - W)ᴴ) := by
      rw [hD, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      unfold traceR
      rw [Matrix.trace_mul_comm, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul]
    have hRho (B : Matrix (Fin r) (Fin r) ℂ) : traceR (ρ * B) = (r : ℝ)⁻¹ * traceR B := by
      simp only [ρ, smul_mul_assoc, Matrix.one_mul, traceR, Matrix.trace_smul,
        Complex.smul_re, smul_eq_mul]
    have hScale : traceR ((A - W) * ρ * (A - W)ᴴ) =
        (r : ℝ)⁻¹ * traceR ((A - W) * (A - W)ᴴ) := by
      change traceR ((A - W) * ((r : ℝ)⁻¹ • 1) * (A - W)ᴴ) = _
      simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, traceR,
        Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
    change traceR _ ≤ 2 * (1 - ∑ i, traceR (ρ * _)) at hNear
    simp only [hScale, hRho, ← Finset.mul_sum] at hNear
    rw [hTr, ← hAA, leakage_on_isometry A hA E hE, Fintype.card_fin]
    have hh := (mul_le_mul_of_nonneg_left hNear hr'.le)
    field_simp [hr'.ne'] at hh
    exact hh

end Papers.LowTotalDegree.BCSHalting.ALTPartitionRound
