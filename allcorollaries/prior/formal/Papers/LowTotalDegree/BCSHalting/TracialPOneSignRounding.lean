module

public import Papers.LowTotalDegree.BCSHalting.TracialArbitrarySignRounding
public import Papers.LowTotalDegree.BCSHalting.EJPOneProjection
public import Papers.LowTotalDegree.BCSHalting.BinaryCoordinateStabilizer
import Mathlib.Tactic

/-! Arbitrary sign rounding for the actual coordinate subgroup and its
finite elementary generating alphabet, rather than an assumed spectral gap. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialPOneSignRounding

open Filter Matrix CenterSignRounding BinaryAdaptedCoordinates BinaryBLRRows
open BinarySpanAngle BinarySpanTransport BinaryLinearElementary ElementaryBlockColumns
open TracialCenterInvariantL2 TracialCenterHamming TracialCenterHammingMetric
open TracialUnitaryQuotient TracialInvariantSignCorrection
open TracialArbitrarySignRounding EJPOneProjection MatrixMachineWitness
open CorrectedCodeMatrixAction PrecisionPOneGroup EJPrecisionBounds HilbertSubgroupProjection
open MatrixRationalSOSSearch MatrixSOSKazhdanInputs

open BinaryCoordinateStabilizer

variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (dim i)))
variable (hΩ : (Ω : Filter ℕ) ≤ atTop)
abbrev CoordGroup (n : ℕ) := CorrectedCodeMatrixAction.elementary (Fin (n + 4))
  MatrixMachineWitness.A

variable (n : ℕ) (φ : CoordGroup n →* GroupQuotient (Ω : Filter ℕ) dim)
variable (hPres : PreservesSigns (G := CoordGroup n) dim Ω Z φ)

local notation "sv" => signVector dim Ω Z
local notation "hdist" => hamming dim Ω Z
local notation "U" => tracialIso (G := CoordGroup n) dim Ω φ
local notation "C" => conjugateSign (G := CoordGroup n) dim Ω Z φ hPres

set_option maxHeartbeats 950000 in
-- The tracial squared displacement is four times Hamming distance.
include hΩ in
theorem round_actual_column (hd : ∀ᶠ i in (Ω : Filter ℕ), 0 < dim i)
    (a : Signs dim Ω Z) {η : ℝ}
    (hη : ∀ s : POneLetter (n + 1), hdist (C (columnGenerator n s).val a) a ≤ η)
    (hη₀ : 0 ≤ η) :
    ∃ r : Signs dim Ω Z,
      (∀ g ∈ spanStabilizer (line (Pi.single (0 : Fin (n + 4)) (1 : ZMod 2))),
        φ g * r.val * (φ g)⁻¹ = r.val) ∧ hdist a r ≤ 4 * (pOneFactor n : ℝ) ^ 2 * η := by
  obtain ⟨r, hFix, hDist⟩ := round_projection dim Ω Z hΩ φ hd hPres (ColumnZero n) a
  have hNorm (s : POneLetter (n + 1)) :
      ‖U (columnGenerator n s).val (sv a) - sv a‖ ≤ 2 * Real.sqrt η := by
    have h := hη s
    have he : U (columnGenerator n s).val (sv a) = sv (C (columnGenerator n s).val a) :=
      signVector_conj dim Ω Z φ (columnGenerator n s).val a hPres
    rw [hamming_eq_sq, ← he] at h
    calc
      _ ≤ Real.sqrt (4 * η) :=
        (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (by linarith)
      _ = _ := by
        have hs : Real.sqrt 4 = 2 := by norm_num
        rw [Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ)), hs]
  have hRes := column_fixed_distance n U (sv a) (2 * Real.sqrt η) (by positivity) hNorm
  rw [Submodule.starProjection_orthogonal_val] at hRes
  change ‖sv a - expectation U (ColumnZero n) (sv a)‖ ≤ _ at hRes
  refine ⟨r, ?_, hDist.trans ?_⟩
  · rw [line_fixColumn]
    exact hFix
  · calc
      _ ≤ ((pOneFactor n : ℝ) * (2 * Real.sqrt η)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hRes 2
      _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt hη₀]; ring

end Papers.LowTotalDegree.BCSHalting.TracialPOneSignRounding
