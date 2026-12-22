module

public import Papers.LowTotalDegree.BCSHalting.TracialBinaryOrbit
import Mathlib.Tactic

/-! For a line-invariant center sign, one zero independent-pair defect
is equivalent to the exact code laws on all binary columns. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialBinaryCode

open Filter Matrix CenterSignRounding BinaryAdaptedCoordinates BinaryBLRRows BinaryFrameTransitivity
open CorrectedCodeMatrixAction TracialCenterInvariantL2 TracialCenterHammingMetric
open TracialUnitaryQuotient TracialBinaryOrbit TracialCenterHamming

variable {I A : Type} [Fintype I] [DecidableEq I] [Ring A] [CharP A 2]
variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (dim i)))

local notation "V" => Columns (I := I)
local notation "S" => Signs dim Ω Z

set_option maxHeartbeats 950000 in
-- Apply the tracial Hamming metric only in the independent-pair branch.
theorem exact_code_of_zero_defect
    (φ : elementary I A →* GroupQuotient (Ω : Filter ℕ) dim)
    (hPres : PreservesSigns (G := elementary I A) dim Ω Z φ)
    (hd : ∀ᶠ i in (Ω : Filter ℕ), 0 < dim i)
    {base : V} (hb : base ≠ 0) (h : S) (hh : Fixed dim Ω Z φ base h)
    {u v : V} (hUV : LinearIndependent (ZMod 2) ![u, v])
    (hZero : defect dim Ω Z φ hPres hb h u v = 0) (a b : V) :
    orbit dim Ω Z φ hPres hb h a * orbit dim Ω Z φ hPres hb h b =
      orbit dim Ω Z φ hPres hb h (a + b) := by
  by_cases ha : a = 0
  · subst a
    rw [orbit_zero, one_mul, zero_add]
  by_cases hb' : b = 0
  · subst b
    rw [orbit_zero, mul_one, add_zero]
  by_cases hab : a = b
  · subst b
    rw [BinaryBLRRows.add_self, orbit_zero]
    exact Subtype.ext (TracialCenterSignModule.sign_square dim (Ω : Filter ℕ) Z
      (orbit dim Ω Z φ hPres hb h a).property)
  have hAB := independent_pair_of_distinct ha hb' hab
  have he := (defect_uniform dim Ω Z φ hPres hb h hh hUV hAB).trans hZero
  let _ : MetricSpace S := hammingMetric dim Ω Z hd
  exact dist_eq_zero.mp he

end Papers.LowTotalDegree.BCSHalting.TracialBinaryCode
