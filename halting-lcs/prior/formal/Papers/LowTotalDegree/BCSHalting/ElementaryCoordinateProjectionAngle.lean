module

public import Papers.LowTotalDegree.BCSHalting.ElementaryCoordinateAngle
public import Papers.LowTotalDegree.BCSHalting.ProjectionAngleFromCorrelation
import Mathlib.Tactic

/-! The exact operator-norm angle for the actual coordinate subgroups
of the elementary matrix group, from the complementary-block Kazhdan
movement bound. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ElementaryCoordinateProjectionAngle

open CorrectedCodeMatrixAction ElementaryBlockColumns
open ElementaryTupleFixedGeometry ElementaryCoordinateAngle
open HilbertSubgroupProjection FixedSpanAngleAveraging ProjectionAngleFromCorrelation

variable {I A K L H : Type} [Fintype I] [DecidableEq I] [Ring A] [CharP A 2]
variable [Fintype K] [Fintype L] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable (U : elementary I A →* H ≃ₗᵢ[ℝ] H) (D : Set I)

local notation "CC" => ElementaryTupleFixedGeometry.Complement

/-- For two disjoint extra tuples of dimension at most two, the
projector angle is at most the manuscript's θ = 10⁻⁴. -/
theorem coordinate_projection_angle [Fintype (CC D)]
    (f : K ↪ CC D) (g : L ↪ CC D) (hfg : ¬ overlap f g)
    (hm : 10 ^ (12 : ℕ) - 2 ≤ (Fintype.card (CC D) : ℝ))
    (hk : Fintype.card K ≤ 2) (hl : Fintype.card L ≤ 2)
    (hKaz : KazhdanMovement U D (1 / 1000)) :
    ‖(expectation U (outside (tupleSpan D f))).comp
        (expectation U (outside (tupleSpan D g))) - expectation U (outside D)‖ ≤ 1 / 10000 := by
  have hDV : fixed U (outside D) ≤ fixed U (outside (tupleSpan D f)) :=
    fixed_anti U (outside_anti Set.subset_union_left)
  have hDW : fixed U (outside D) ≤ fixed U (outside (tupleSpan D g)) :=
    fixed_anti U (outside_anti Set.subset_union_left)
  apply projection_angle _ _ _ hDV hDW _ (by norm_num)
  intro v hv hvD w hw hwD hvNorm hwNorm
  have hk' : (Fintype.card K : ℝ) ≤ 2 := by exact_mod_cast hk
  have hl' : (Fintype.card L : ℝ) ≤ 2 := by exact_mod_cast hl
  have hprod : (Fintype.card K : ℝ) * Fintype.card L ≤ 2 * 2 :=
    mul_le_mul hk' hl' (Nat.cast_nonneg _) (by norm_num)
  have hmReal : (999999999998 : ℝ) ≤ Fintype.card (CC D) := by
    calc
      _ = (10 : ℝ) ^ (12 : ℕ) - 2 := by norm_num
      _ ≤ _ := hm
  have hm' : 0 < (Fintype.card (CC D) : ℝ) := by linarith only [hmReal]
  have hSize : (Fintype.card K : ℝ) * Fintype.card L < Fintype.card (CC D) :=
    hprod.trans_lt (by linarith only [hmReal])
  exact (coordinate_angle U D f g hfg v w hvNorm hwNorm hv hw hvD hwD
    (1 / 1000) (by norm_num) hm' hSize hKaz).trans
    (numeric_angle _ _ _ hm hk' (Nat.cast_nonneg _) hl')

end Papers.LowTotalDegree.BCSHalting.ElementaryCoordinateProjectionAngle
