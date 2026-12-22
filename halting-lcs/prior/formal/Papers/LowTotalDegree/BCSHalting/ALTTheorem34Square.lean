module

public import Papers.LowTotalDegree.BCSHalting.ALTSupportedPolar
public import Papers.LowTotalDegree.BCSHalting.ALTPartialPolarLipschitz
public import Papers.LowTotalDegree.BCSHalting.ALTPartitionRound
public import Papers.LowTotalDegree.BCSHalting.ALTStretchChoice
public import Papers.LowTotalDegree.BCSHalting.ALTStretchBounds
import Mathlib.Tactic

/-! ALT Lemma 3.4 on one square ambient space, with an unnormalized trace.
The single rounded partial isometry works simultaneously for all intertwining
pairs that preserve the range partition. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTTheorem34Square

open Matrix Round ALTPartitionStretch ALTStretchProjection ALTPartitionRound ALTStretchChoice
open ALTStretchBounds ALTSupportedPolar ALTPartialPolarLipschitz ALTProjectionThreshold
open SlofstraSixRows ALTStretchTrace
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

variable {n j : Type} [Fintype n] [DecidableEq n] [Fintype j]

local notation "Mat" => Matrix n n ℂ

theorem polar_intertwines (J C P : Mat) (hP : IsProj P) (hJ : Jᴴ * J = P)
    (hJP : J * P = J) (hC : C.PosSemidef) (hPC : P * C = C)
    (b : ℝ) (hb : b • P ≤ C) (U V : unitary Mat) :
    b * ‖(V : Mat) * J - J * (U : Mat)‖ ≤
      ‖(V : Mat) * (J * C) - (J * C) * (U : Mat)‖ := by
  let u : Mat := U
  let v : Mat := V
  let A := v * J
  let B := J * u
  let Q := uᴴ * P * u
  let D := uᴴ * C * u
  have hu : uᴴ * u = 1 := Unitary.coe_star_mul_self U
  have hu' : u * uᴴ = 1 := Unitary.coe_mul_star_self U
  have hv : vᴴ * v = 1 := Unitary.coe_star_mul_self V
  have hA : Aᴴ * A = P := by
    unfold A
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc vᴴ, hv,
      Matrix.one_mul, hJ]
  have hB : Bᴴ * B = Q := by
    unfold B Q
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc uᴴ, ← Matrix.mul_assoc Jᴴ, hJ,
      Matrix.mul_assoc uᴴ]
  have hD : D.PosSemidef := hC.conjTranspose_mul_mul_same u
  have hB' : B * Q = B := by
    unfold B Q
    calc
      _ = J * (u * uᴴ) * P * u := by noncomm_ring
      _ = _ := by rw [hu', Matrix.mul_one, hJP]
  have hQ : IsProj Q := by
    refine ⟨(hB ▸ Matrix.posSemidef_conjTranspose_mul_self B).isHermitian.eq, ?_⟩
    calc
      Q * Q = (Bᴴ * B) * Q := congrArg (fun X : Mat => X * Q) hB.symm
      _ = Bᴴ * (B * Q) := Matrix.mul_assoc _ _ _
      _ = Q := by rw [hB', hB]
  have hDb : b • Q ≤ D := by
    apply Matrix.le_iff.mpr
    have h := (Matrix.le_iff.mp hb).conjTranspose_mul_mul_same u
    simpa only [Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, smul_mul_assoc] using h
  have hQD : Q * D = D := by
    unfold Q D
    calc
      _ = uᴴ * (P * (u * uᴴ) * C) * u := by noncomm_ring
      _ = _ := by rw [hu', Matrix.mul_one, hPC]
  have h := partial_polar_lipschitz A B C D b
    (by rw [hA, show A * P = A from by unfold A; rw [Matrix.mul_assoc, hJP]])
    (by rw [hB, hB'])
    (hA.symm ▸ hP.one_sub.posSemidef) (hB.symm ▸ hQ.one_sub.posSemidef)
    hC.isHermitian.eq hD.isHermitian.eq
    (by rw [hA, hPC]) (by rw [hB, hQD]) (hA.symm ▸ hb) (hB.symm ▸ hDb)
  have hProd : B * D = J * C * u := by
    unfold B D
    calc
      _ = (J * (u * uᴴ)) * C * u := by noncomm_ring
      _ = _ := by rw [hu', Matrix.mul_one]
  rw [hProd, show A * C = v * (J * C) by simp [A, Matrix.mul_assoc]] at h
  exact h

theorem perturb_defect (Y Z : Mat) (U V : unitary Mat) :
    ‖(V : Mat) * Z - Z * (U : Mat)‖ ≤
      ‖(V : Mat) * Y - Y * (U : Mat)‖ + 2 * ‖Y - Z‖ := by
  let A := (V : Mat) * Y - Y * (U : Mat)
  let B := (V : Mat) * (Z - Y)
  let C := (Y - Z) * (U : Mat)
  have h : (V : Mat) * Z - Z * (U : Mat) = A + B + C := by
    unfold A B C
    noncomm_ring
  rw [h]
  have hb : ‖B‖ = ‖Y - Z‖ := by
    unfold B
    rw [frobenius_unitary_mul, norm_sub_rev]
  have hc : ‖C‖ = ‖Y - Z‖ := frobenius_mul_unitary _ _
  have e := (norm_add_le (A + B) C).trans (add_le_add (norm_add_le A B) (le_refl ‖C‖))
  rw [hb, hc] at e
  simpa only [two_mul, add_assoc] using e

theorem orthogonalize_supported_square [Nonempty j]
    (t : ℝ) (ht : 0 < t) (E : j → Mat) (hE : Partition E)
    (P Y : Mat) (hY : Yᴴ * Y = P) (hP₂ : P * P = P) :
    ∃ Z : Mat, Zᴴ * Z = P ∧ (∀ i, E i * (Z * Zᴴ) = (Z * Zᴴ) * E i) ∧
      ∀ U V : unitary Mat, (∀ i, (V : Mat) * E i = E i * (V : Mat)) →
        ‖(V : Mat) * Z - Z * (U : Mat)‖ ^ 2 ≤
          2 * Real.exp (4 * t) * ‖(V : Mat) * Y - Y * (U : Mat)‖ ^ 2 +
          8 * (((Fintype.card n : ℝ) / 2 + 1) / t) := by
  have hP : IsProj P :=
    ⟨(hY ▸ Matrix.posSemidef_conjTranspose_mul_self Y).isHermitian.eq, hP₂⟩
  obtain ⟨a, ha, hSmall⟩ := exists_stretch_small_leakage t ht E hE P Y hY hP₂
  have ha' (i : j) : a i ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioo_subset_Icc_self (ha i)
  let A := blockStretch t E Y a
  have hAP : A * P = A := by
    unfold A blockStretch
    rw [Matrix.mul_assoc, mulVec_source_projection P Y hY hP₂]
  have hL := blockStretch_gram_lower t ht.le E hE Y a ha'
  change Real.exp (-t) ^ 2 • (Yᴴ * Y) ≤ Aᴴ * A at hL
  rw [hY] at hL
  obtain ⟨J, C, hJ, hJP, hC, hPC, hJC, hCb, hJJ⟩ :=
    exists_supported_polar A P hP hAP (blockGram_unit t E hE P Y hY hP₂ a)
      (Real.exp (-t)) (Real.exp_pos _) hL
  obtain ⟨Z, hZ, hZComm, hNear⟩ := round_partial_isometry P J hJ hP₂ E hE
  have hNear' : ‖J - Z‖ ^ 2 ≤ ((Fintype.card n : ℝ) / 2 + 1) / t := by
    rw [frobenius_sq_trace]
    change ALTTraceCoverage.traceR ((J - Z)ᴴ * (J - Z)) ≤ _
    rw [hJJ] at hNear
    refine hNear.trans ((mul_le_mul_of_nonneg_left hSmall (by norm_num)).trans_eq ?_)
    field_simp
  refine ⟨Z, hZ, hZComm, ?_⟩
  intro U V hVE
  have h1 := polar_intertwines J C P hP hJ hJP hC hPC (Real.exp (-t)) hCb U V
  rw [hJC] at h1
  have hA' : (V : Mat) * A - A * (U : Mat) =
      blockExp t E a * ((V : Mat) * Y - Y * (U : Mat)) := by
    unfold A blockStretch
    rw [← Matrix.mul_assoc (V : Mat), blockExp_comm t E a (V : Mat) hVE]
    noncomm_ring
  have h2 := h1.trans (hA'.symm ▸ blockExp_mul_bound t ht.le E hE a ha'
    ((V : Mat) * Y - Y * (U : Mat)))
  have hM : ‖(V : Mat) * J - J * (U : Mat)‖ ≤
      Real.exp (2 * t) * ‖(V : Mat) * Y - Y * (U : Mat)‖ := by
    apply (mul_le_mul_iff_left₀ (Real.exp_pos (-t))).mp
    have hExp : Real.exp (2 * t) * Real.exp (-t) = Real.exp t := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ = Real.exp (-t) * ‖(V : Mat) * J - J * (U : Mat)‖ := mul_comm _ _
      _ ≤ Real.exp t * ‖(V : Mat) * Y - Y * (U : Mat)‖ := h2
      _ = _ := by rw [← hExp]; ring
  have hSq := (pow_le_pow_left₀ (norm_nonneg _)
    ((perturb_defect J Z U V).trans (add_le_add hM le_rfl)) 2)
  rw [show Real.exp (4 * t) = Real.exp (2 * t) ^ 2 by
    rw [pow_two, ← Real.exp_add]; congr 1; ring]
  nlinarith [sq_nonneg (Real.exp (2 * t) * ‖(V : Mat) * Y - Y * (U : Mat)‖ - 2 * ‖J - Z‖)]

end Papers.LowTotalDegree.BCSHalting.ALTTheorem34Square
