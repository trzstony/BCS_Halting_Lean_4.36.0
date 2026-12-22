module

public import Papers.LowTotalDegree.BCSHalting.CVYFullPhysicalComplement
public import Papers.LowTotalDegree.BCSHalting.CVYFullSpectralAmbientSlice
import Mathlib.Tactic

/-! The exact complementary score at the manuscript's coefficient
`γ = 1/(2m)`, on the original trace normalization. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYFullComplementNormalizedScore

open Matrix Finset Round ALTCornerGapFrame CVYFullSpectralAmbientSlice
open CVYFullHermitianDefects CVYFullPhysicalComplement
open scoped Matrix.Norms.Frobenius

private theorem normalize_score (m D C A B L Z : ℝ) (hm : 0 < m) (hD : 0 < D)
    (hZ : 0 ≤ Z) (hRaw : C - (A + B) / m ≤ Z) (hDom : B / m ≤ 2 * L) :
    (1 / (2 * m)) * (C / D - (A / D) / m - 2 * (L / D)) ≤ Z / (D * m) := by
  let q := C / D - (A / D) / m - 2 * (L / D)
  have hZ' : 0 ≤ Z / (D * m) := div_nonneg hZ (mul_nonneg hD.le hm.le)
  by_cases hq : 0 ≤ q
  · have ha : C - A / m - 2 * L ≤ Z := by
      rw [add_div] at hRaw
      linarith only [hRaw, hDom]
    have hqEq : (1 / m) * q = (C - A / m - 2 * L) / (D * m) := by
      dsimp only [q]
      field_simp
    have hEq : (1 / m) * q ≤ Z / (D * m) :=
      hqEq ▸ div_le_div_of_nonneg_right ha (mul_nonneg hD.le hm.le)
    have hγ : (1 : ℝ) / (2 * m) ≤ 1 / m :=
      div_le_div_of_nonneg_left zero_le_one hm (by linarith)
    exact (mul_le_mul_of_nonneg_right hγ hq).trans hEq
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_le.mp hq).le).trans hZ'

variable {n F S : Type} [Fintype n] [Nonempty n] [DecidableEq n] [Field F]
variable [Algebra (ZMod 2) F] [Finite F] [CharP F 2] [Fintype S] [Nonempty S]
local notation "M" => Matrix n n ℂ
local notation "m" => (Fintype.card S : ℝ)
local notation "D" => (Fintype.card n : ℝ)

set_option maxHeartbeats 600000 in
-- Normalize the actual frame score, then substitute the generator-law domination.
theorem complement_score_gamma (gen : S ↪ F) (hgen : ∀ s, gen s ≠ 0)
    (U : S → unitary M) (P : M) (hP : IsProj P) (μ : S → ℝ)
    (hDom : ∀ s, 1 / m ≤ 2 * μ s) :
    let Q := 1 - P
    let u := (∑ s, tau (1 - hermPart (U s) * hermPart (U s))) / m
    let ell := ∑ s, μ s * normSq (Q * (U s : M) * P)
    ∃ J : Matrix n (Fin Q.rank) ℂ, ∃ π : Multiplicative F →* unitary (Matrix (Fin Q.rank)
        (Fin Q.rank) ℂ), Jᴴ * J = 1 ∧ J * Jᴴ = Q ∧
      (1 / (2 * m)) * (tau Q - u - 2 * ell) ≤
        (∑ s, tau (hermPart (U s) * lift J (π (Multiplicative.ofAdd (gen s))))) / m := by
  dsimp only
  let Q := 1 - P
  obtain ⟨J, π, hJ, hQ, hZ, hRaw⟩ := physical_complement_score gen hgen U P hP
  refine ⟨J, π, hJ, hQ, ?_⟩
  let C := Q.trace.re
  let a (s : S) := (1 - hermPart (U s) * hermPart (U s)).trace.re
  let b (s : S) := ‖Q * (U s : M) * P‖ ^ 2
  let Z := ∑ s, (hermPart (U s) * lift J (π (Multiplicative.ofAdd (gen s)))).trace.re
  have hl : (∑ s, b s) / m ≤ 2 * ∑ s, μ s * b s := by
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [div_eq_mul_inv, mul_comm (b s), ← one_div, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hDom s) (sq_nonneg _)
  have h := normalize_score m D C (∑ s, a s) (∑ s, b s) (∑ s, μ s * b s) Z
    (by positivity) (by positivity) hZ hRaw hl
  simpa only [tau, normSq, ← Finset.sum_div, ← mul_div_assoc, div_div,
    C, a, b, Z, Q] using h

end Papers.LowTotalDegree.BCSHalting.CVYFullComplementNormalizedScore
