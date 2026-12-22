module

public import Papers.LowTotalDegree.BCSHalting.ALTLowThreshold
import Mathlib.Tactic

/-! ALT Theorem 4.3, Step 2: on the terminal covering sum, the actual
low spectral cut has a small trace. The verified finite correction
then applies to the same ordered projections. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTStoppedCoverage

open Matrix Round ALTNormalizedCoarea ALTLowThreshold ALTStackEnergy ALTSpectralRankTrace
open ALTResolventBoundarySymmetry ALTResolventCoverage ALTTraceCoverage ALTTheorem36
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

variable {d k : Type} [Fintype d] [DecidableEq d] [Fintype k] [Nonempty d] [Nonempty k]

local notation "M" => Matrix d d ℂ

def cutoffWidth (κ : ℝ) : ℝ := √(κ / 512) - √(κ / 1024)

theorem cutoffWidth_pos (κ : ℝ) (hκ : 0 < κ) : 0 < cutoffWidth κ := by
  unfold cutoffWidth
  exact sub_pos.mpr (Real.sqrt_lt_sqrt (by positivity) (by linarith))

theorem trace_of_stopped_cut (U : k → unitary M) (S : M) (hS : S.PosSemidef)
    (κ : ℝ) (hκ : 0 < κ) (s : ℝ)
    (hE : normalizedEnergy U (CFC.sqrt S) ≤ 2 * s)
    (hStop : ∀ P : M, IsProj P → P ≤ lowCut S (κ / 512) →
      (κ / 256) * normalizedTrace P ≤ normalizedEnergy U P)
    (η : ℝ) (hη : η ≤ κ / 1024) :
    lowCount S hS η / Fintype.card d ≤ 128 * √(2 * s) / (κ * cutoffWidth κ) := by
  obtain ⟨θ, hθ₀, hθ₁, hUE⟩ :=
    exists_low_cut U S hS (κ / 1024) (κ / 512) (by positivity) (by linarith)
  let P := lowCut S θ
  have hp := hStop P (lowCut_isProj S hS.isHermitian θ)
    (lowCut_mono S hS.isHermitian hθ₁.le)
  have hw := cutoffWidth_pos κ hκ
  have he : cutoffWidth κ * ((κ / 256) * normalizedTrace P) ≤ (1 / 2) * √(2 * s) :=
    (mul_le_mul_of_nonneg_left hp hw.le).trans
      (hUE.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hE) (by norm_num)))
  have hP : normalizedTrace P ≤ 128 * √(2 * s) / (κ * cutoffWidth κ) := by
    apply (le_div_iff₀ (mul_pos hκ hw)).mpr
    calc
      _ = 256 * (cutoffWidth κ * ((κ / 256) * normalizedTrace P)) := by ring
      _ ≤ 256 * ((1 / 2) * √(2 * s)) := mul_le_mul_of_nonneg_left he (by norm_num)
      _ = _ := by ring
  have hmono := lowCount_mono S hS (hη.trans hθ₀)
  refine (div_le_div_of_nonneg_right hmono (by positivity : 0 ≤ (Fintype.card d : ℝ))).trans ?_
  change traceR (lowCut S θ) / Fintype.card d ≤ _ at hP
  rwa [lowCut_trace S hS] at hP

theorem stopped_covering_family (U : k → unitary M) (F : ℕ → M)
    (hF : ∀ i, IsProj (F i)) (m : ℕ) (κ η s : ℝ)
    (hκ : 0 < κ) (hη : 0 < η) (hη' : η ≤ 1 / 8) (hηκ : η ≤ κ / 1024)
    (hTrace : (∑ i : Fin (m + 1), normalizedTrace (F i.val)) ≤ 3)
    (hEnergy : (∑ i : Fin (m + 1), normalizedEnergy U (F i.val)) ≤ s)
    (hs : s ≤ Real.exp (-η⁻¹ ^ 4))
    (hStop : ∀ P : M, IsProj P → P ≤ lowCut (prefixSum F (m + 1)) (κ / 512) →
      (κ / 256) * normalizedTrace P ≤ normalizedEnergy U P)
    (hRate : normalizedTrace (F 0) + 128 * √(2 * s) / (κ * cutoffWidth κ) ≤ η) :
    ∃ V : Fin m → M,
      (∀ i, IsProj ((V i)ᴴ * V i) ∧ IsProj (V i * (V i)ᴴ)) ∧
      (∀ i l, i ≠ l → ((V i)ᴴ * V i) * ((V l)ᴴ * V l) = 0) ∧
      (∀ i, ((V i)ᴴ * V i).rank ≤ (F (i.val + 1)).rank) ∧
      (∑ i, normalizedEnergy U (V i)) ≤ 1200 * η ^ 2 ∧
      (∑ i, normalizedTrace
        (prefixSum F (i.val + 1) * prefixSum F (i.val + 1) * (V i * (V i)ᴴ))) ≤ 3 * η ∧
      normalizedTrace (1 - ∑ i, (V i)ᴴ * V i) ≤ 12 * η := by
  let S := prefixSum F (m + 1)
  have hP (i : ℕ) := (hF i).posSemidef
  have hS : S.PosSemidef := prefixSum_pos F hP _
  have hSE := sum_sqrt_energy U (fun i : Fin (m + 1) => F i.val)
    (fun i => hF i.val) hTrace
  rw [Fin.sum_univ_eq_sum_range] at hSE
  have hSE' : normalizedEnergy U (CFC.sqrt S) ≤ 2 * s :=
    hSE.trans (mul_le_mul_of_nonneg_left hEnergy (by norm_num))
  have hLow := trace_of_stopped_cut U S hS κ hκ s hSE' hStop η hηκ
  have hd : 0 < (Fintype.card d : ℝ) := by exact_mod_cast Fintype.card_pos
  have hCov : traceR (F 0) + lowCount S hS η ≤ η * Fintype.card d := by
    apply (div_le_iff₀ hd).mp
    rw [add_div]
    exact (add_le_add_right hLow (normalizedTrace (F 0))).trans hRate
  exact correction U F hP (fun i => (hF i).2) m η hη hη' hTrace (hEnergy.trans hs) hCov

end Papers.LowTotalDegree.BCSHalting.ALTStoppedCoverage
