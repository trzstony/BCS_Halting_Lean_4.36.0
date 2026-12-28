import NativeQuadraticAnalyticSelectedSpec
import NativeQuadraticAnalyticSelectedActualSelectWithLiveControls
import NativeQuadraticAnalyticSelectedActualChosenFirstBoundary
import NativeQuadraticAnalyticSelectedActualPickedActionConclusion

set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 4000
set_option quotPrecheck false
open scoped BigOperators Topology Matrix.Norms.Frobenius

namespace HaltingLCS.QuadraticSelected
open HaltingLCS.LiteralTests
open Filter Matrix Papers.LowTotalDegree.BCSHalting
open HaltingLCS.AuxiliaryGap HaltingLCS.ActualSelectedBlock HaltingLCS.ActualCornerErrors
open HaltingLCS.AuxiliaryGap.GermALTCenterPartition
open PrecisionCoordinateReconstruction BaseRestrictionGap
open HaltingLCS.DesignatedCorner CenterSignRounding CenterMaskedRankModel CenterRankClassAlgebra
open CenterMarkovBoundary CenterMarkovNormalized CornerBasisTransfer
open WeightedCutBoundary WeightedCutGlobal WeightedCutIteration WeightedAlmostErgodic
open scoped ComplexOrder

noncomputable section
variable (Ω : Ultrafilter ℕ) (T : ℕ → Spec) (r : ℕ) (hr : 4 < r)
variable (mark : ∀ i, Mark (T i)) (dim : ℕ → ℕ)
variable (U₀ : ∀ i, JN (T i) r hr (mark i) → U (Fin (dim i)))
variable (π : ∀ i, PairRepr (D := Fin (dim i)) (T i) r hr) (hd : ∀ i, 0 < dim i)
variable (hMean : Tendsto (fun i => rootMean (T i) r hr (mark i) (U₀ i) (π i)) (Ω : Filter ℕ) (𝓝 0))
local instance (i : ℕ) : Fintype (V1 (T i)) := actualFirstSpaceFintype T i
local instance : Fintype {a : Fin 3 × Fin 3 // a.1 ≠ a.2} := MatrixMachineWitness.offDiagonalFintype 3
local instance : Nonempty Seed := Fintype.card_pos_iff.mp (by rw [seed_card]; decide)

include hd hMean in
/-- Apply the literal weighted estimates to the contradiction sequence.
All finite tests in the last step are formed on its selected,
marker-detecting corner, not on an independently reconstructed tuple. -/
theorem actual_rounded_periodic
    (hΩ : (Ω : Filter ℕ) ≤ atTop) (hRank : 10^(12 : ℕ) ≤ r)
    (hMarker : Tendsto (fun i => max 0 (1 / 4 -
      (SlofstraSixRows.hsDistance (replacedMarker (T i) r hr (mark i) (π i)) 1) ^ 2))
      (Ω : Filter ℕ) (𝓝 0)) :
    ∀ᶠ i in (Ω : Filter ℕ), NativeQuadraticAnalytic.FiniteMarkedModel (T i).rels (mark i).val := by
  obtain ⟨M,hModel,κ,hκ,_,⟨D⟩⟩ := actualRankAndPartition Ω T r hr mark dim U₀ π hd hΩ hMean
  let _ (i : ℕ) : Fintype (M i).J := (M i).fintype
  let _ (i : ℕ) : DecidableEq (M i).J := (M i).decEq
  let _ (i : ℕ) : Nonempty (Fin (AmpDim T dim i)) :=
    ⟨⟨0,amplified_dim_pos (D := fun i => V1 (T i)) hd i⟩⟩
  let _ (i : ℕ) (j : (M i).J) : NeZero ((M i).size j) := (M i).size_pos j
  let _ (i : ℕ) (j : (M i).J) : NeZero ((M i).mult j) := (M i).mult_pos j
  let _ : Nonempty (GermFirstBlock.FirstPairs r) := GermFirstBlock.firstPairs_nonempty hr
  let Z := concreteAmplifiedAtoms T dim M
  let hZ := concreteAmplifiedAtoms_ne T dim M
  let W := actualAmplifiedFirstWalk Ω T r hr mark dim U₀ π hd hMean
  let K := actualMixedTuple Ω T r hr mark dim U₀ π hd hMean
  let Y (i : ℕ) := LiveLabel Z W hZ Ω D i
  let Q₀ (i : ℕ) (y : Y i) := liveProjection Z W hZ Ω D i y
  have hPart (i : ℕ) := livePartition Z W hZ Ω D i
  have hne₀ (i : ℕ) (y : Y i) : Q₀ i y ≠ 0 := y.property
  have hMem₀ (i : ℕ) (y : Y i) : Q₀ i y ∈ (M i).algebra :=
    actual_rank_cut_mem T dim M i (CenterPartitionSupport.bits (D.label i) y.val)
  let H := actual_amplified_live_controls Ω T r hr mark dim U₀ π hd hMean hΩ M hModel Q₀ hPart hne₀ hMem₀
  let C := Classical.choose H
  let HC := Classical.choose_spec H
  let v := Classical.choose HC.2
  let Hv := Classical.choose_spec HC.2
  let ρ := Classical.choose Hv
  let hSel := actual_select_with_live_controls Ω T r hr mark dim U₀ π hd hMean M hΩ hModel D hMarker
  obtain ⟨_,⟨hρ₀,_,hPol,hNear,hRev⟩,y,hGood,hExit,hLit,hChain,hTab,hPerm,hExtra⟩ := hSel
  let Q (i : ℕ) := Q₀ i (y i)
  let F (i : ℕ) := WeightedPartitionFixed.fiber (D.label i) (y i).val
  let n (i : ℕ) := (M i).size
  let m (i : ℕ) := (M i).mult
  let E (i : ℕ) := (M i).transport
  have hQ (i : ℕ) : (Q i).IsHermitian := ((hPart i).pos (y i)).isHermitian
  have hQQ (i : ℕ) : Q i * Q i = Q i := (hPart i).idem (y i)
  have hne (i : ℕ) : Q i ≠ 0 := hne₀ i (y i)
  have hMem (i : ℕ) : Q i ∈ rankAlgebra (n i) (m i) (E i) := hMem₀ i (y i)
  have hTr (i : ℕ) : 0 < (Q i).trace.re :=
    liveCut_trace_pos Ω T r hr mark dim U₀ π hd hMean Z hZ D y i
  have hρ : Tendsto (fun i => ρ i (y i)) (Ω : Filter ℕ) (𝓝 0) :=
    squeeze_zero (fun i => hρ₀ i _) (fun i => le_add_of_nonneg_right (localLeakage_nonneg (K i) (Q i))) hExtra
  have hLeak : Tendsto (fun i => localLeakage (K i) (Q i)) (Ω : Filter ℕ) (𝓝 0) :=
    squeeze_zero (fun _ => localLeakage_nonneg _ _) (fun i => le_add_of_nonneg_left (hρ₀ i _)) hExtra
  obtain ⟨α,hα,hα₀,hFirst⟩ := actual_chosen_first_boundary Ω T r hr mark dim U₀ π hd hMean Z hZ D y hLeak hExit
  let B (i : ℕ) := Classical.choice (liveCut_letter_coords Ω T r hr mark dim U₀ π hd hMean Z hZ D y i)
  have hBits (i : ℕ) : CenterPartitionSupport.bits (D.label i) (y i).val = cutBits (F i) :=
    actual_fiber_mask (D.label i) (y i).val
  have hMask : Q = fun i => cutAmbient (n i) (m i) (cutBits (F i)) (E i) := by
    funext i
    change cutProj (Z i) (CenterPartitionSupport.bits (D.label i) (y i).val) =
      cutAmbient (n i) (m i) (cutBits (F i)) (E i)
    rw [hBits i]
    rfl
  have hExit' : Tendsto (fun i => WeightedCutBoundary.boundary (w (Z i) (W i)) (cutBits (F i)) /
      cutMass (μ (Z i)) (cutBits (F i))) (Ω : Filter ℕ) (𝓝 0) := by
    apply hExit.congr
    intro i
    change WeightedCutBoundary.boundary (w (Z i) (W i)) (CenterPartitionSupport.bits (D.label i) (y i).val) /
      cutMass (μ (Z i)) (CenterPartitionSupport.bits (D.label i) (y i).val) = _
    rw [hBits i]
  exact actual_picked_action_periodic Ω T r hr mark dim U₀ π hd hMean
    n m E F Q hQ hQQ hne B α hα hα₀ hFirst hLit hChain hTab hPerm
    hΩ hRank hMask hMem hTr (div_pos hκ (by norm_num)) (hGood.mono fun _ h => h.2.2) hExit'
    (hGood.mono fun _ h => h.2.1) (fun i s => v i s (y i)) (fun i => ρ i (y i)) hρ hLeak
    (fun i s => hPol i (y i) s) C (fun i X => hNear i (y i) X) (fun i X => hRev i (y i) X)

end
end HaltingLCS.QuadraticSelected

#print axioms HaltingLCS.QuadraticSelected.actual_rounded_periodic
