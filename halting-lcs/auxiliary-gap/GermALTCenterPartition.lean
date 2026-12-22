import GermALTModel
import GermActualCenterPartition

/-! Apply the actual ALT output to its finite centers, and then to the
literal first-block weighted center walk. No independent center or
walk-gap premise is supplied to the partition. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace HaltingLCS.AuxiliaryGap.GermALTCenterPartition

open Filter
open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.CenterWalk
open HaltingLCSExtendSplits (manuscriptGeometry)
open HaltingLCSExtendTraceGerm
open HaltingLCSExtendGerm
open PrecisionCoordinateReconstruction
open CenterMarkovNormalized
open ALTModelCenterAtoms

noncomputable section

local instance : Nonempty Seed := Fintype.card_pos_iff.mp (by rw [seed_card]; decide)

variable {r : ℕ} {hr : 4 < r} [Fact (4 < r)]
variable {D E : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, AddCommGroup (D n)]
variable [∀ n, Module (ZMod 2) (D n)] [∀ n, AddCommGroup (E n)] [∀ n, Module (ZMod 2) (E n)]
variable {dim : ℕ → ℕ} {Ω : Ultrafilter ℕ}
variable (A : ApproxRoots (↑Ω : Filter ℕ) dim D E (manuscriptGeometry r hr))

local instance : Nonempty (GermFirstBlock.FirstPairs r) :=
  GermFirstBlock.firstPairs_nonempty (Fact.out : 4 < r)

local notation "need" => GermFirstBlock.need (D := D)
local notation "dd" => dimensions dim need
local notation "U" => reconstructionTuple dim need (GermRootCoordinates.family A)

theorem amplified_dim_pos (hDim : ∀ i, 0 < dim i) (i : ℕ) : 0 < dd i := by
  unfold dimensions
  rw [Fintype.card_prod, Fintype.card_fin, growing_auxiliary_dimension]
  exact Nat.mul_pos (hDim i) (by positivity)

theorem actual_rank_and_center_partition
    (hUnit : ∀ᶠ n in (↑Ω : Filter ℕ), A.unit n ≠ 0)
    (hΩ : (Ω : Filter ℕ) ≤ atTop) (hDim : ∀ i, 0 < dim i) :
    ∃ M : ∀ i, ALTRankAlgebraData.Data (d := Fin (dd i)),
      let _ (i : ℕ) : Fintype (M i).J := (M i).fintype
      let _ (i : ℕ) : DecidableEq (M i).J := (M i).decEq
      let _ (i : ℕ) : Nonempty (Fin (dd i)) := ⟨⟨0,amplified_dim_pos hDim i⟩⟩
      let Z := rankAtoms dd M
      let V := rootsSample (GermFirstBlock.firstRoots A)
      let μZ := fun i => μ (Z i)
      let W := fun i => w (Z i) (V i)
      let hW := walkReversible Z V
      let hPos := fun i => mass_positive (Z i) (atom_ne_zero dd M i)
      RankDataModels dd Ω U M ∧
      ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ Nonempty (WeightedInvariant.ExpandingPartitionConclusion μZ W hW hPos Ω κ) := by
  obtain ⟨M,hM⟩ := GermRootCoordinates.actual_germ_rank_model A hUnit hΩ hDim
  obtain ⟨S,coords,hunit⟩ := A.exists_extension_coordinates hUnit
  let _ (i : ℕ) : Fintype (M i).J := (M i).fintype
  let _ (i : ℕ) : DecidableEq (M i).J := (M i).decEq
  let _ (i : ℕ) : Nonempty (Fin (dd i)) := ⟨⟨0,amplified_dim_pos hDim i⟩⟩
  exact ⟨M,hM,GermActualCenterPartition.actual_center_partition A coords hunit M hΩ hM⟩

end

end HaltingLCS.AuxiliaryGap.GermALTCenterPartition
