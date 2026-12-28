import NativeQuadraticAnalyticSelectedSpec
import ActualSelectedActionBundle
import NativeQuadraticAnalyticSelectedActualSelectedWalkEdit
import NativeQuadraticAnalyticSelectedActualMixedCommutant
import NativeQuadraticAnalyticSelectedActualMixedGroupJoin
import NativeQuadraticAnalyticSelectedActualPickedPeriodic
import NativeQuadraticAnalyticSelectedActualAmplifiedAtoms

set_option autoImplicit false
set_option synthInstance.checkSynthOrder false
set_option quotPrecheck false
set_option maxHeartbeats 3400000
set_option maxRecDepth 4000
open scoped BigOperators Topology Matrix.Norms.Frobenius

namespace HaltingLCS.QuadraticSelected
open HaltingLCS.LiteralTests
open Filter Matrix Papers.LowTotalDegree.BCSHalting
open HaltingLCS.AuxiliaryGap
open HaltingLCS.DetectingSupport hiding BinaryAlgebra
open HaltingLCS.ActualSelectedBlock HaltingLCS.ActualCornerErrors
open HaltingLCSCornerBoundary HaltingLCSRootWords HaltingLCSExtendSplits
open HaltingLCSExtendCornerGerm HaltingLCSExtendTable
open BaseRestrictionGap CornerBasisTransfer CornerWordTransport
open HaltingLCS.DesignatedCorner HaltingLCS.SpectralRoots HaltingLCS.AuxiliaryGap.Parabolic
open HaltingLCSExtendInput HaltingLCSExtendGerm HaltingLCSExtendWords.Base
open HaltingLCS.CenterWalk CenterMarkovBoundary CenterMarkovNormalized
open CenterMaskedRankModel CenterMaskedInternalRankModel CenterRankClassAlgebra CenterRankExpectation
open WeightedCutBoundary WeightedCutGlobal WeightedCutIteration WeightedAlmostErgodic
open BlockDiagonalGap CenterSignRounding
open SlofstraSixRows (frobenius_eq_sqrt_trace)

noncomputable section
variable (Ω : Ultrafilter ℕ)
variable (T : ℕ → Spec) (r : ℕ) (hr : 4 < r)
variable (mark : ∀ i, Mark (T i)) (dim : ℕ → ℕ)
variable (U₀ : ∀ i, JN (T i) r hr (mark i) → U (Fin (dim i)))
variable (π : ∀ i, PairRepr (D := Fin (dim i)) (T i) r hr)
local notation "nd" => actualAmplificationNeed T
local notation "dd" => dimensions dim (actualAmplificationNeed T)

variable (hd : ∀ i, 0 < dim i)
variable (hMean : Tendsto (fun i => rootMean (T i) r hr (mark i) (U₀ i) (π i))
  (Ω : Filter ℕ) (𝓝 0))
local instance (i : ℕ) : Fintype (V1 (T i)) := actualFirstSpaceFintype T i
local instance : Fintype {a : Fin 3 × Fin 3 // a.1 ≠ a.2} := MatrixMachineWitness.offDiagonalFintype 3
local instance : Nonempty HaltingLCS.AuxiliaryGap.Seed := ⟨⟨⟨(0,1),by decide⟩,(0,0)⟩⟩
variable [Nonempty (GermFirstBlock.FirstPairs r)] [∀ i, Nonempty (Fin (AmpDim T dim i))]

variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (n m : ∀ i, J i → ℕ) [∀ i j, NeZero (n i j)] [∀ i j, NeZero (m i j)]
variable (E : ∀ i, CenterMaskedRankModel.Model (n i) (m i) ≃⋆ₐ[ℂ] Matrix (Fin (AmpDim T dim i)) (Fin (AmpDim T dim i)) ℂ)
variable (F : ∀ i, Finset (J i))
local notation "S" => fun i => cutBits (F i)
local notation "Z₀" => fun i => fullAtoms (n i) (m i) (E i)
local notation "Qc" => fun i => cutAmbient (n i) (m i) (cutBits (F i)) (E i)
local notation "UM" => actualMixedTuple Ω T r hr mark dim U₀ π hd hMean
local notation "UP" => actualAmplifiedFirstWalk Ω T r hr mark dim U₀ π hd hMean
local notation "V" => actualAmplifiedAssignment T r hr mark dim (actualAmplificationNeed T) U₀ π

variable (Q : ∀ i, Matrix (Fin (dimensions dim (actualAmplificationNeed T) i))
  (Fin (dimensions dim (actualAmplificationNeed T) i)) ℂ)
variable (hQ : ∀ i, (Q i).IsHermitian) (hQQ : ∀ i, Q i*Q i = Q i) (hne : ∀ i, Q i ≠ 0)
variable (B : ∀ i, CornerCoordinates (Q i))
variable (α : ℕ → ℝ) (hα : Tendsto α (Ω : Filter ℕ) (𝓝 0))
variable (hα0 : ∀ i, 0 ≤ α i)
variable (hFirst : ∀ i p a, HaltingLCSCornerBoundary.boundary (Q i) ‖Q i‖
  (namedRoot (T i) r hr (actualAmplifiedAssignment T r hr mark dim (actualAmplificationNeed T) U₀ π i) p
    (firstInclude (T i) a)) ≤ α i)
variable (hLit : Tendsto (fun i => literalCornerBudget (T i) r hr ((actualAmplifiedAssignment T r hr mark dim (actualAmplificationNeed T) U₀ π) i) (Q i)) (Ω : Filter ℕ) (𝓝 0))
variable (hChain : ∀ p : Chain r hr, Tendsto (fun i => chainCornerBudget (T i) r hr ((actualAmplifiedAssignment T r hr mark dim (actualAmplificationNeed T) U₀ π) i) (Q i) p)
  (Ω : Filter ℕ) (𝓝 0))
variable (hTab : Tendsto (fun i => tableCornerBudget (T i) r hr ((actualAmplifiedAssignment T r hr mark dim (actualAmplificationNeed T) U₀ π) i) (Q i)) (Ω : Filter ℕ) (𝓝 0))

variable (hPerm : Tendsto (fun i => permCornerBudget (T i) r hr (actualAmplifiedAssignment T r hr mark dim (actualAmplificationNeed T) U₀ π i) (Q i)) (Ω : Filter ℕ) (𝓝 0))

include B hQ hQQ hne hα hα0 hFirst hLit hChain hTab hPerm in
/-- The single selected cut supplies both the relative commutant and the
held walk. Its expression as a rank-label mask identifies the sign
coordinates used in extraction with the ones on this very cut. -/
theorem actual_picked_action_periodic
    (hΩ : (Ω : Filter ℕ) ≤ atTop) (hRank : 10^(12 : ℕ) ≤ r)
    (hMask : Q = Qc)
    (hMem : ∀ i, Q i ∈ rankAlgebra (n i) (m i) (E i))
    (hTr : ∀ i, 0 < (Q i).trace.re)
    {κ : ℝ} (hκ : 0 < κ)
    (hExp : ∀ᶠ i in (Ω : Filter ℕ),
      Expands (μ (Z₀ i)) (fun C => WeightedCutBoundary.boundary (w (Z₀ i) (UP i)) (cutBits C)) κ (F i))
    (hExit : Tendsto (fun i => WeightedCutBoundary.boundary (w (Z₀ i) (UP i)) (cutBits (F i)) /
      cutMass (μ (Z₀ i)) (cutBits (F i))) (Ω : Filter ℕ) (𝓝 0))
    (hMark : ∀ᶠ i in (Ω : Filter ℕ), 1/8 ≤ markerAt (Q i)
      (HaltingGroupWitness.value (V i) (markerWord (T i) r hr (mark i))))
    (v : ∀ i, MixKind r × V1 (T i) → CornerUnitary (Q i))
    (ρ : ℕ → ℝ) (hρ : Tendsto ρ (Ω : Filter ℕ) (𝓝 0))
    (hLeak : Tendsto (fun i => localLeakage (UM i) (Q i)) (Ω : Filter ℕ) (𝓝 0))
    (hMPol : ∀ i s, (‖(UM i s).val * Q i - (v i s).val‖ / Real.sqrt (Q i).trace.re) ^ 2 ≤
      cutEnergy (Q i) (UM i s) (Q i))
    (C : ℝ)
    (hNear : ∀ i (X : LocalContraction (Q i)),
      ‖(X.val - CenterRankExpectation.ambient (n i) (m i) (E i) X.val : Matrix (Fin (AmpDim T dim i)) (Fin (AmpDim T dim i)) ℂ)‖ ^ 2 / (Q i).trace.re ≤
        C * (𝔼 s, cutEnergy (Q i) (v i s).val X.val) + ρ i)
    (hRev : ∀ i (X : LocalContraction (Q i)), ambient (n i) (m i) (E i) X.val = X.val →
      (𝔼 s, cutEnergy (Q i) (v i s).val X.val) ≤ ρ i) :
    ∀ᶠ i in (Ω : Filter ℕ), NativeQuadraticAnalytic.FiniteMarkedModel (T i).rels (mark i).val := by
  subst Q
  let Q := Qc
  let R := pickedRootData Ω T r hr mark dim U₀ π Q hQ hQQ hne B α hα hα0 hFirst hLit hChain hTab
  let hI := pickedRootData_include Ω T r hr mark dim U₀ π Q hQ hQQ hne B α hα hα0 hFirst hLit hChain hTab
  let hU := pickedRootData_unit Ω T r hr mark dim U₀ π Q hQ hQQ hne B α hα hα0 hFirst hLit hChain hTab
  let pol := pickedPolar T r hr mark dim U₀ π Q hQ hQQ
  let p := pickedEdit T r hr mark dim U₀ π Q α
  have hp := pickedEdit_null Ω T r hr mark dim U₀ π Q α hα hChain hTab
  have hpol := pickedPolar_edit T r hr mark dim U₀ π Q hQ hQQ hne α hα0 hFirst
  have hName := pickedRootData_compatible Ω T r hr mark dim U₀ π Q hQ hQQ hne B α hα hα0 hFirst hLit hChain hTab
  obtain ⟨S₀,coords,hu⟩ := selected_exists_coordinates Ω T r hr (fun i => CornerBasisTransfer.rank (B i)) R hU
  let A := R.extensionInput coords hu
  have hLoc := actual_mixed_relative_commutant Ω T r hr mark dim U₀ π hd hMean Q B v
    hTr hLeak hMPol C ρ hρ n m E hMem hNear hRev
  have hMixed (a : ∀ i, MixKind r × V1 (T i)) : Tendsto
      (fun i => ‖(UM i (a i)).val * Q i - (v i (a i)).val‖ / Real.sqrt (Q i).trace.re) (Ω : Filter ℕ) (𝓝 0) := by
    apply squeeze_zero (fun _ => by positivity) _
      (actual_mixed_editBound_null Ω T r hr mark dim U₀ π hd hMean Q hLeak)
    intro i
    exact actual_mixed_uniform_polar Ω T r hr mark dim U₀ π hd hMean i (Q i) (hTr i) (v i) (hMPol i) (a i)
  have hRoot (q : Root r hr) (a : ∀ i, V2 (T i)) : Tendsto
      (fun i => ‖(V i (.root q.val.1 q.val.2 q.property (a i).val)).val * Q i -
        (pol i (.root q.val.1 q.val.2 q.property (a i).val)).val‖ / Real.sqrt (Q i).trace.re) (Ω : Filter ℕ) (𝓝 0) := by
    apply squeeze_zero (fun _ => by positivity) _ hp
    intro i
    have he : ‖Q i‖ = Real.sqrt (Q i).trace.re := by
      rw [frobenius_eq_sqrt_trace, (hQ i).eq, hQQ i]
    rw [← he]
    exact hpol i _
  have hGroup := actual_mixed_group Ω T r hr mark dim U₀ π hd hMean Q B v R hI coords hu pol hName hMixed hRoot
  have hAux := actual_ordered_root_commutes_aux Ω T r hr mark dim U₀ π hd hMean Q B v R hI coords hu pol hName hMixed hRoot hQ hQQ
  let walkPol := actualWalkPolar T r hr Q pol
  have walkEdit := actual_walk_polar_edit Ω T r hr mark dim U₀ π hd hMean Q pol hQ hQQ p hpol
  have hTable := actual_literal_walk_table Ω T r hr dim Q B pol R coords hu hI hName
  have hAction := actual_selected_diagonal_action_bundle (AmpDim T dim) n m E F B Ω v hr A
    (Set.range (originalCoeffSection Ω coords)) (selectedAuxClass Ω T r dim Q B v)
    UP walkPol hLoc hGroup (originalCoeffSection_one Ω _ R coords hu)
    (originalCoeffSection_generates Ω coords) hAux hΩ hTr hκ hExp hExit p hp walkEdit hTable
  exact actual_picked_periodic Ω T r hr mark dim U₀ π Q hQ hQQ hne B α hα hα0 hFirst hLit hChain hTab
    coords hu hPerm (oldAtoms (AmpDim T dim) n m S E B) hΩ hRank hAction hMark

end
end HaltingLCS.QuadraticSelected

#print axioms HaltingLCS.QuadraticSelected.actual_picked_action_periodic
