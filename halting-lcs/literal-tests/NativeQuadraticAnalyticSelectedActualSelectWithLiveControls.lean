import NativeQuadraticAnalyticSelectedSpec
import NativeQuadraticAnalyticSelectedActualCenterModelLive
import NativeQuadraticAnalyticSelectedActualSelectionInput

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 4000
set_option quotPrecheck false
open scoped BigOperators Topology Matrix.Norms.Frobenius

namespace HaltingLCS.QuadraticSelected
open HaltingLCS.LiteralTests
open Filter Matrix Papers.LowTotalDegree.BCSHalting
open HaltingLCS.AuxiliaryGap HaltingLCS.ActualSelectedBlock HaltingLCS.ActualCornerErrors
open HaltingLCS.AuxiliaryGap.GermALTCenterPartition
open PrecisionCoordinateReconstruction BaseRestrictionGap

noncomputable section
local instance : Fintype {a : Fin 3 × Fin 3 // a.1 ≠ a.2} := MatrixMachineWitness.offDiagonalFintype 3
variable (Ω : Ultrafilter ℕ) (T : ℕ → Spec) (r : ℕ) (hr : 4 < r)
variable (mark : ∀ i, Mark (T i)) (dim : ℕ → ℕ)
variable (U₀ : ∀ i, JN (T i) r hr (mark i) → U (Fin (dim i)))
variable (π : ∀ i, PairRepr (D := Fin (dim i)) (T i) r hr) (hd : ∀ i, 0 < dim i)
variable (hMean : Tendsto (fun i => rootMean (T i) r hr (mark i) (U₀ i) (π i)) (Ω : Filter ℕ) (𝓝 0))
local instance (i : ℕ) : Fintype (V1 (T i)) := actualFirstSpaceFintype T i
local instance : Nonempty Seed := Fintype.card_pos_iff.mp (by rw [seed_card]; decide)

variable (M : ∀ i, ALTRankAlgebraData.Data (d := Fin (AmpDim T dim i)))

set_option linter.defProp false in
/-- The exact rank model supplies the mixed local controls on every live
fiber before the cut is chosen. A single application of the selector
costs both the local mean slack and the mixed generator leakage. -/
def actual_select_with_live_controls {κ : ℝ}
    (hΩ : (Ω : Filter ℕ) ≤ atTop)
    (hModel : RankDataModels (AmpDim T dim) Ω
      (reconstructionTuple dim (actualAmplificationNeed T)
        (GermRootCoordinates.family (firstApprox Ω T r hr mark dim U₀ π hd hMean))) M) :=
  let jf (i : ℕ) : Fintype (M i).J := (M i).fintype
  let jd (i : ℕ) : DecidableEq (M i).J := (M i).decEq
  let an (i : ℕ) : Nonempty (Fin (AmpDim T dim i)) :=
    ⟨⟨0,amplified_dim_pos (D := fun i => V1 (T i)) hd i⟩⟩
  letI := jf
  letI := jd
  letI := an
  letI : Nonempty (GermFirstBlock.FirstPairs r) := GermFirstBlock.firstPairs_nonempty hr
  let sf (i : ℕ) : Fintype (GermFirstBlock.FirstPairs r × V1 (T i)) := inferInstance
  let sn (i : ℕ) : Nonempty (GermFirstBlock.FirstPairs r × V1 (T i)) := inferInstance
  letI := sf
  letI := sn
  let Z := concreteAmplifiedAtoms T dim M
  let hZ := concreteAmplifiedAtoms_ne T dim M
  let W := actualAmplifiedFirstWalk Ω T r hr mark dim U₀ π hd hMean
  let K := actualMixedRoot dim (actualAmplificationNeed T)
    (GermRootCoordinates.family (firstApprox Ω T r hr mark dim U₀ π hd hMean))
  fun (D : @ActualCenterConclusion (fun i => (M i).J) jf jd (AmpDim T dim) an
        (fun i => GermFirstBlock.FirstPairs r × V1 (T i)) sf sn Z W hZ Ω κ)
      (hMarker : Tendsto (fun i => max 0 (1 / 4 -
        (SlofstraSixRows.hsDistance (replacedMarker (T i) r hr (mark i) (π i)) 1) ^ 2))
        (Ω : Filter ℕ) (𝓝 0)) =>
    let Y (i : ℕ) := LiveLabel Z W hZ Ω D i
    let Q (i : ℕ) (y : Y i) := liveProjection Z W hZ Ω D i y
    have hQ (i : ℕ) := livePartition Z W hZ Ω D i
    have hne (i : ℕ) (y : Y i) : Q i y ≠ 0 := y.property
    have hMem (i : ℕ) (y : Y i) : Q i y ∈ (M i).algebra := by
      exact actual_rank_cut_mem T dim M i (CenterPartitionSupport.bits (D.label i) y.val)
    let H := actual_amplified_live_controls Ω T r hr mark dim U₀ π hd hMean
      hΩ M hModel Q hQ hne hMem
    let C := Classical.choose H
    let HC := Classical.choose_spec H
    let v := Classical.choose HC.2
    let Hv := Classical.choose_spec HC.2
    let ρ := Classical.choose Hv
    let Hρ := Classical.choose_spec Hv
    let extra (i : ℕ) (y : Y i) := ρ i y + localLeakage (K i) (Q i y)
    have he (i : ℕ) (y : Y i) : 0 ≤ extra i y :=
      add_nonneg (Hρ.1 i y) (localLeakage_nonneg (K i) (Q i y))
    have hExtra : Tendsto (liveExtraMean Z W hZ Ω D extra) (Ω : Filter ℕ) (𝓝 0) := Hρ.2.1
    let V := actualAmplifiedAssignment T r hr mark dim (actualAmplificationNeed T) U₀ π
    let ζ (i : ℕ) := max 0 (1 / 4 - markerGlobal
      (HaltingGroupWitness.value (V i) (markerWord (T i) r hr (mark i))))
    have hW : ∀ᶠ i in (Ω : Filter ℕ), 1 / 4 - ζ i ≤
        markerGlobal (HaltingGroupWitness.value (V i) (markerWord (T i) r hr (mark i))) := by
      refine Eventually.of_forall fun i => ?_
      dsimp only [ζ]
      linarith only [le_max_right (0 : ℝ)
        (1 / 4 - markerGlobal (HaltingGroupWitness.value (V i) (markerWord (T i) r hr (mark i))))]
    let hs := amplified_selection_limits T r hr mark dim (actualAmplificationNeed T) U₀ π Ω hMean hMarker
    let chooses := @choose_actual_center_block_with_table_and_perm (fun i => (M i).J) jf jd (AmpDim T dim) an
      (fun i => GermFirstBlock.FirstPairs r × V1 (T i)) sf sn Z W hZ Ω κ D T r hr mark V extra he hs.1 hExtra ζ hs.2 hW
    let both := And.intro Hρ chooses
    And.intro HC.1 both

end
end HaltingLCS.QuadraticSelected

#print axioms HaltingLCS.QuadraticSelected.actual_select_with_live_controls
