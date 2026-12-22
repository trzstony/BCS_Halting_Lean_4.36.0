import ActualAmbientMixedControls
import GermALTCenterPartition

/-! The original-coefficient averaged ambient estimates for the same concrete
rank model as the first-block center partition. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace HaltingLCS.ActualSelectedBlock

open Filter
open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.AuxiliaryGap
open HaltingLCSExtendSplits (manuscriptGeometry)
open HaltingLCSExtendTraceGerm
open HaltingLCSExtendGerm
open PrecisionCoordinateReconstruction
open TracialMatrixQuotient TracialHilbertAction CenterRankExpectation ALTSignedMatrixFamily
open scoped BigOperators Matrix.Norms.Frobenius Topology ComplexOrder

noncomputable section
local instance : Nonempty Seed := Fintype.card_pos_iff.mp (by rw [seed_card]; decide)

variable {r : ℕ} {hr : 4 < r}
variable {D E : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, AddCommGroup (D n)]
variable [∀ n, Module (ZMod 2) (D n)] [∀ n, AddCommGroup (E n)] [∀ n, Module (ZMod 2) (E n)]
variable {dim : ℕ → ℕ} {Ω : Ultrafilter ℕ}
variable (A : ApproxRoots (↑Ω : Filter ℕ) dim D E (manuscriptGeometry r hr))

local notation "need" => GermFirstBlock.need (D := D)
local notation "dd" => dimensions dim need
local notation "T" => GermRootCoordinates.family A
local notation "U" => reconstructionTuple dim need T

set_option maxHeartbeats 1000000 in
theorem actual_germ_ambient_mean_controls
    (hUnit : ∀ᶠ n in (↑Ω : Filter ℕ), A.unit n ≠ 0)
    (hΩ : (Ω : Filter ℕ) ≤ atTop) (hDim : ∀ i, 0 < dim i)
    (B : ∀ i, ALTRankAlgebraData.Data (d := Fin (dd i)))
    (hB : RankDataModels dd Ω U B) :
    let _ (i : ℕ) : Fintype (B i).J := (B i).fintype
    let _ (i : ℕ) : DecidableEq (B i).J := (B i).decEq
    let expectation (i : ℕ) := ambient (B i).size (B i).mult (B i).transport
    ∃ C : ℝ, 0 ≤ C ∧ ∃ β₁ β₂ : ℕ → ℝ, Tendsto β₁ Ω (𝓝 0) ∧ Tendsto β₂ Ω (𝓝 0) ∧
      (∀ i, 0 ≤ β₁ i) ∧ (∀ i, 0 ≤ β₂ i) ∧
      (∀ i (X : M dd i), Contraction X → ‖X - expectation i X‖ ^ 2 / dd i ≤
        C * meanEnergy (actualMixedRoot dim need T i) X + β₁ i) ∧
      ∀ i (X : M dd i), Contraction X → expectation i X = X →
        meanEnergy (actualMixedRoot dim need T i) X ≤ β₂ i := by
  let _ (i : ℕ) : Fintype (B i).J := (B i).fintype
  let _ (i : ℕ) : DecidableEq (B i).J := (B i).decEq
  let _ (i : ℕ) (j : (B i).J) : NeZero ((B i).mult j) := (B i).mult_pos j
  have hdd (i : ℕ) : 0 < dd i := by
    unfold dimensions
    rw [Fintype.card_prod, Fintype.card_fin, growing_auxiliary_dimension]
    exact Nat.mul_pos (hDim i) (by positivity)
  let _ : Nontrivial (L2 dd Ω) := ALTTheorem24.completed_nontrivial dd Ω (.of_forall hdd)
  obtain ⟨κ,hκ,hκ',hgap⟩ := GermRootCoordinates.actual_germ_spectral_input_from_nonzero A hUnit
  exact exists_actual_ambient_controls dim need T Ω (fun i => (B i).size)
    (fun i => (B i).mult) (fun i => (B i).transport) (fun _ => le_rfl)
    κ hκ hκ' hΩ (ALTActualGapSmoothing.whole_gap_of_complement dd Ω U κ hgap) hB

end
end HaltingLCS.ActualSelectedBlock
