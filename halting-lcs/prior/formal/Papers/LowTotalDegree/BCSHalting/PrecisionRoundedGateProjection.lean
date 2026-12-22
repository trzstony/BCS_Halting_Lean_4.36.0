module

public import Papers.LowTotalDegree.BCSHalting.TracialConcreteListSpec
public import Papers.LowTotalDegree.BCSHalting.TracialFixedColumnProjection
public import Papers.LowTotalDegree.BCSHalting.PrecisionCountersequenceGaps
import Mathlib.Tactic

/-! Replace the full germ-column projection by the constant-column
projection in the actual finite-letter defect bound. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionRoundedGateProjection

open Filter Matrix CenterSignRounding MatrixSOSKazhdanInputs EJPrecisionBounds
open EJPOneProjection TracialPOneSignRounding TracialFixedColumnProjection
open TracialFiniteCodeDefect TracialCenterInvariantL2 TracialHilbertAction
open TracialMatrixQuotient TracialQuotientAction TracialBoundedClosure
open TracialCenterMeanCoefficients
open TracialUnitaryQuotient (GroupQuotient)
open HilbertSubgroupProjection

variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (dim i)))
variable {G : Type} [Group G] (φ : G →* GroupQuotient (Ω : Filter ℕ) dim)

set_option maxHeartbeats 2200000 in
-- The maximum is over the same constant first-column letters in both the SOS and BLR estimates.
theorem projected_sq_bound_for_defect
    (hΩ : (Ω : Filter ℕ) ≤ atTop) (hPres : PreservesSigns dim Ω Z φ)
    (n : ℕ) (ψ : CoordGroup n →* G) (P : Subgroup G)
    (hHP : (ColumnZero n).map ψ ≤ P)
    (hTransfer : ∀ Y : BSeq dim, BoundBy dim 1 Y → (∀ i, coefficientBox dim Z i (Y.val i)) →
      (∀ g ∈ (ColumnZero n).map ψ, exactAction dim Ω φ g (q dim Ω Y) = q dim Ω Y) →
        ∀ g ∈ P, exactAction dim Ω φ g (q dim Ω Y) = q dim Ω Y)
    (R : Reps dim Ω (L := POneLetter (n + 1)) φ)
    (hGen : ∀ s, R.generator s = ψ (columnGenerator n s).val)
    (a : Signs dim Ω Z) :
    ‖signVector dim Ω Z a - expectation (tracialIso dim Ω φ) P (signVector dim Ω Z a)‖ ^ 2 ≤
      4 * (pOneFactor n : ℝ) ^ 2 * eta Z R hPres a := by
  rw [projected_sign_eq_of_internal_transfer dim Ω Z φ hΩ hPres _ P hHP hTransfer a]
  apply projected_sign_sq_bound_of_POne dim Ω Z φ n ψ hPres a
  · intro s
    simpa only [hGen] using eta_upper Z R hPres a s
  · exact eta_nonneg Z R hPres a

end Papers.LowTotalDegree.BCSHalting.PrecisionRoundedGateProjection
