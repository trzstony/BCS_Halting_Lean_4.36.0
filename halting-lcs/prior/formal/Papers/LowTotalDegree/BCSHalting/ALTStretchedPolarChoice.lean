module

public import Papers.LowTotalDegree.BCSHalting.ALTTheorem34Square
import Mathlib.Tactic

/-! Retaining an imposed target corner through actual diagonal stretching
and polar replacement. This permits exact rectangular orthogonalization. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTStretchedPolarChoice

open Matrix Round ALTPartitionStretch ALTStretchProjection ALTStretchChoice ALTStretchBounds
open ALTSupportedPolar ALTTheorem34Square ALTStretchTrace
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

variable {n j : Type} [Fintype n] [DecidableEq n] [Fintype j] [Nonempty j]

local notation "Mat" => Matrix n n ℂ

theorem exists_stretched_polar (t : ℝ) (ht : 0 < t) (E : j → Mat) (hE : Partition E)
    (P Y : Mat) (hY : Yᴴ * Y = P) (hP₂ : P * P = P) :
    ∃ J : Mat, Jᴴ * J = P ∧ J * P = J ∧
      (∑ i, leakage (E i) (J * Jᴴ)) ≤ ((Fintype.card n : ℝ) / 2 + 1) / (2 * t) ∧
      (∀ F : Mat, F * Y = Y → (∀ i, F * E i = E i * F) → F * J = J) ∧
      ∀ U V : unitary Mat, (∀ i, (V : Mat) * E i = E i * (V : Mat)) →
        ‖(V : Mat) * J - J * (U : Mat)‖ ≤
          Real.exp (2 * t) * ‖(V : Mat) * Y - Y * (U : Mat)‖ := by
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
  refine ⟨J, hJ, hJP, ?_, ?_, ?_⟩
  · simpa only [hJJ] using hSmall
  · intro F hFY hFE
    have hFA : F * A = A := by
      unfold A blockStretch
      rw [← Matrix.mul_assoc F, blockExp_comm _ _ _ _ hFE, Matrix.mul_assoc, hFY]
    have hFJ : F * (J * Jᴴ) = J * Jᴴ := by
      rw [hJJ]
      unfold rangeProjection
      rw [← Matrix.mul_assoc F, ← Matrix.mul_assoc F, hFA]
    calc
      F * J = F * ((J * Jᴴ) * J) := by rw [Matrix.mul_assoc J, hJ, hJP]
      _ = (F * (J * Jᴴ)) * J := (Matrix.mul_assoc _ _ _).symm
      _ = J := by rw [hFJ, Matrix.mul_assoc, hJ, hJP]
  · intro U V hVE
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
    exact hM

end Papers.LowTotalDegree.BCSHalting.ALTStretchedPolarChoice
