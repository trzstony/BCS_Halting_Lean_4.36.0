module

public import Papers.LowTotalDegree.BCSHalting.ALTProjectionTrace
import Mathlib.Tactic

/-! The final matrix-coordinate step of ALT Theorem 2.4. Given the
two good-coordinate estimates on the positive smoothing of a projection,
the cut is a genuine projection with all three requested estimates. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTProjectionImprove

open Matrix ALTNormalizedCoarea ALTProjectionThreshold ALTProjectionTrace ALTHermitianCoarea
open scoped ComplexOrder

variable {n k : Type} [Fintype n] [DecidableEq n] [Fintype k]
  [Nonempty n] [Nonempty k]

omit [DecidableEq n] in
theorem normalizedTrace_nonneg (X : Matrix n n ℂ) (hX : X.PosSemidef) :
    0 ≤ normalizedTrace X :=
  div_nonneg (Complex.nonneg_iff.mp hX.trace_nonneg).1 (by positivity)

theorem exists_middle_third_cut (U : k → unitary (Matrix n n ℂ))
    (X : Matrix n n ℂ) (hX : X.PosSemidef) :
    ∃ s, 1 / 3 < s ∧ s ≤ 2 / 3 ∧
      normalizedEnergy U (spectralCut hX.isHermitian s) ≤
        6 * √(normalizedTrace X * normalizedEnergy U X) := by
  obtain ⟨s, hs1, hs2, hS⟩ := exists_common_normalized_threshold U (fun _ : Unit => X)
    (fun _ => hX) (1 / 3) (2 / 3) (by norm_num) (by norm_num)
  refine ⟨s, hs1, hs2, ?_⟩
  let t := normalizedTrace X
  let e := normalizedEnergy U X
  have ht : 0 ≤ t := normalizedTrace_nonneg X hX
  have h := hS
  simp only [Finset.univ_unique, Finset.sum_singleton] at h
  have hE : normalizedEnergy U (spectralCut hX.isHermitian s) ≤
      3 * (√((3 / 2) * t) * √e) := by
    have hn : t / (2 * (1 / 3)) = (3 / 2) * t := by ring
    change (2 / 3 - 1 / 3) * normalizedEnergy U (spectralCut hX.isHermitian s) ≤
      √(t / (2 * (1 / 3))) * √e at h
    rw [hn] at h
    linarith
  refine hE.trans ?_
  rw [← Real.sqrt_mul (by positivity : 0 ≤ (3 / 2) * t), mul_assoc,
    Real.sqrt_mul (by norm_num : 0 ≤ (3 / 2 : ℝ))]
  have hthree : √(3 / 2 : ℝ) ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  linarith [mul_le_mul_of_nonneg_right hthree (Real.sqrt_nonneg (t * e))]

/-- The rounded output has small boundary, stays close, and preserves
a definite fraction of trace. The hypotheses are the good-projection
coordinate estimates (2.11), trace preservation, and small input boundary. -/
theorem improve_good_projection (U : k → unitary (Matrix n n ℂ))
    (P Z : Matrix n n ℂ) (hP : Pᴴ = P) (hP₂ : P * P = P) (hZ : Z.PosSemidef)
    (κ α : ℝ) (hκ : 0 < κ) (hα : 0 ≤ α)
    (hTrace : normalizedTrace Z = normalizedTrace P)
    (hDist : normalizedDistSq P Z ≤ (4 / κ) * normalizedEnergy U P)
    (hSmoothed : normalizedEnergy U Z ≤ α ^ 2 * normalizedTrace P / 36)
    (hInput : normalizedEnergy U P ≤ κ * normalizedTrace P / 64) :
    ∃ F : Matrix n n ℂ, Fᴴ = F ∧ F * F = F ∧
      normalizedDistSq P F ≤ (36 / κ) * normalizedEnergy U P ∧
      (1 / 3) * normalizedTrace P ≤ normalizedTrace F ∧
      normalizedTrace F ≤ (5 / 3) * normalizedTrace P ∧
      normalizedEnergy U F ≤ α * normalizedTrace P := by
  obtain ⟨s, hs1, hs2, hse⟩ := exists_middle_third_cut U Z hZ
  let F := spectralCut hZ.isHermitian s
  obtain ⟨hF, hF₂⟩ := spectralCut_isProj hZ.isHermitian s
  have ht : 0 ≤ normalizedTrace P := normalizedTrace_nonneg P (projection_pos P hP hP₂)
  have hFd : normalizedDistSq P F ≤ (36 / κ) * normalizedEnergy U P := by
    have h := normalized_threshold_distance Z P hZ.isHermitian hP hP₂ s hs1.le hs2
    calc
      _ ≤ 9 * normalizedDistSq P Z := h
      _ ≤ 9 * ((4 / κ) * normalizedEnergy U P) := by gcongr
      _ = _ := by ring
  have hSqrt : √(normalizedTrace P * normalizedEnergy U Z) ≤
      α * normalizedTrace P / 6 := by
    apply (Real.sqrt_le_left (by positivity)).2
    have hh := mul_le_mul_of_nonneg_left hSmoothed ht
    nlinarith only [hh]
  have hFe : normalizedEnergy U F ≤ α * normalizedTrace P := by
    change normalizedEnergy U F ≤ _ at hse
    rw [hTrace] at hse
    linarith
  have hNine : (36 / κ) * normalizedEnergy U P ≤ (9 / 16) * normalizedTrace P := by
    calc
      _ ≤ (36 / κ) * (κ * normalizedTrace P / 64) := by gcongr
      _ = _ := by field_simp; ring
  have hT := (normalized_trace_diff_le P F hP hP₂ hF hF₂).trans (hFd.trans hNine)
  rw [abs_le] at hT
  exact ⟨F, hF, hF₂, hFd, by linarith [hT.1], by linarith [hT.2], hFe⟩

end Papers.LowTotalDegree.BCSHalting.ALTProjectionImprove
