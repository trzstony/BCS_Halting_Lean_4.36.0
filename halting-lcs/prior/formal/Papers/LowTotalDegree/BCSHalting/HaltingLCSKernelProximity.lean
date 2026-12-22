module

public import Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelCurveCorrection
public import Papers.LowTotalDegree.Polynomials
import Mathlib.Tactic

/-! From corrected branch distances to the original weighted input
distance, including the large-loss fallback. The branch losses in the
last theorem still require a construction and a sampler proof. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelProximity

open Finset CVY CVY.Weighted HaltingLCSCodeView
open scoped BigOperators

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m d : ℕ}

theorem polynomial_detection (P : MvPolynomial (Fin m) F) (hP : P ≠ 0)
    (hdeg : P.totalDegree ≤ 2 * d) (hq : 4 * d ≤ Fintype.card F) :
    1 / 2 ≤ 𝔼 z : Fin m → F, if MvPolynomial.eval z P ≠ 0 then (1 : ℝ) else 0 := by
  have hsize : 0 < (Fintype.card F : ℝ) := by positivity
  have hdegree : (P.totalDegree : ℝ) ≤ (Fintype.card F : ℝ) / 2 := by
    have h1 : (P.totalDegree : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hdeg
    have h2 : 4 * (d : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq
    linarith only [h1, h2]
  have hroot := (root_fraction_le hP).trans
    ((div_le_iff₀ hsize).mpr (by linarith only [hdegree]) :
      (P.totalDegree : ℝ) / Fintype.card F ≤ 1 / 2)
  have hcount := card_filter_add_card_filter_not (s := (univ : Finset (Fin m → F)))
    (fun z => MvPolynomial.eval z P = 0)
  have hcard : 0 < (Fintype.card F : ℝ) ^ m := by positivity
  have hcardeq : ((univ.filter (fun z : Fin m → F => MvPolynomial.eval z P = 0)).card : ℝ) +
      ((univ.filter (fun z : Fin m → F => MvPolynomial.eval z P ≠ 0)).card : ℝ) =
      (Fintype.card F : ℝ) ^ m := by
    rw [← Nat.cast_add, hcount]
    simp
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow]
  have hroot' := (div_le_iff₀ hcard).mp hroot
  apply (le_div_iff₀ hcard).mpr
  linarith only [hroot', hcardeq]

omit [Field F] [Fintype F] [DecidableEq F] in
theorem inputDistance_le_one {n : ℕ} (C : Submodule Bit (Word n))
    (μ : PMF (Fin n)) (x : Word n) : inputDistance C μ x ≤ 1 := by
  calc
    _ ≤ distPMF μ x (0 : C).val := nearest_le C μ x 0
    _ ≤ bitRealExpect μ (fun _ => 1) :=
      realExpect_mono μ fun j => by unfold mismatch; split <;> norm_num
    _ = 1 := realExpect_const μ 1

omit [Field F] [Fintype F] [DecidableEq F] in
/-- If a nonzero corrected identity would cost at least 1 / 8 in the
uniform partial-check branch and an incorrect bit costs at least 1 / 8 in
the weighted link branch, the claimed proximity bound follows. Here
`r` is a bound for either corrected branch in units of total raw loss. -/
theorem proximity_from_corrected_branches {n : ℕ} (C : Submodule Bit (Word n))
    (μ : PMF (Fin n)) (x y : Word n)
    {e r partialLoss link : ℝ} (hp : partialLoss ≤ r * e) (hl : link ≤ r * e)
    (badPartial : y ∉ C → 1 / 8 ≤ partialLoss)
    (weightedLink : distPMF μ x y ≤ 8 * link) :
    inputDistance C μ x ≤ (8 * r) * e := by
  by_cases h : y ∈ C
  · exact (nearest_le C μ x ⟨y,h⟩).trans
      (weightedLink.trans (by linarith only [hl]))
  · exact (inputDistance_le_one C μ x).trans (by linarith only [hp, badPartial h])

omit [Field F] [Fintype F] [DecidableEq F] in
/-- Unit conversion for the actual equal-three-branch law. The link
estimate is allowed its full replacement cost (half would also suffice). -/
theorem proximity_from_three_branches {n : ℕ} (C : Submodule Bit (Word n))
    (μ : PMF (Fin n)) (x y : Word n)
    {ell rawPartial rawLink repair correctedPartial correctedLink R : ℝ}
    (hEll : 0 ≤ ell) (hPart : 0 ≤ rawPartial) (hLink : 0 ≤ rawLink) (hR : 0 ≤ R)
    (hRepair : repair ≤ (1 + 2 * R) * ell)
    (hCorrectedPartial : correctedPartial ≤ rawPartial + repair)
    (hCorrectedLink : correctedLink ≤ rawLink + repair)
    (hBadPartial : y ∉ C → 1 / 8 ≤ correctedPartial)
    (hBadLink : distPMF μ x y ≤ 8 * correctedLink) :
    inputDistance C μ x ≤ (48 * (1 + R)) * ((ell + rawPartial + rawLink) / 3) := by
  let e := (ell + rawPartial + rawLink) / 3
  have hEll' : ell ≤ 3 * e := by dsimp [e]; linarith only [hPart, hLink]
  have hPart' : rawPartial ≤ 3 * e := by dsimp [e]; linarith only [hEll, hLink]
  have hLink' : rawLink ≤ 3 * e := by dsimp [e]; linarith only [hEll, hPart]
  have hRepair' := hRepair.trans
    (mul_le_mul_of_nonneg_left hEll' (by linarith only [hR] : 0 ≤ 1 + 2 * R))
  have hp : correctedPartial ≤ (6 * (1 + R)) * e := by
    nlinarith only [hCorrectedPartial, hPart', hRepair']
  have hl : correctedLink ≤ (6 * (1 + R)) * e := by
    nlinarith only [hCorrectedLink, hLink', hRepair']
  simpa only [← mul_assoc, show (8 : ℝ) * 6 = 48 by norm_num] using
    proximity_from_corrected_branches C μ x y hp hl hBadPartial hBadLink

end Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelProximity
