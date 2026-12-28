import NativeQuadraticAnalyticSelectedSpec
import NativeQuadraticAnalyticSelectedActualAmplifiedV1Boundary
import NativeQuadraticAnalyticSelectedActualLiveMeanControls

set_option autoImplicit false
set_option quotPrecheck false
set_option linter.unusedSectionVars false

/-! Obtain Step 7's two local inequalities and its original-root polar
family on the very same actual amplified rank partition used by the
literal selector. The selector's extra penalty is ρ plus mean leakage. -/
namespace HaltingLCS.QuadraticSelected
open HaltingLCS.LiteralTests

open Filter Matrix Finset Papers.LowTotalDegree.BCSHalting
open HaltingLCS.AuxiliaryGap HaltingLCS.ActualSelectedBlock
open HaltingLCS.DetectingSupport
open HaltingLCS.AuxiliaryGap.GermALTCenterPartition
open ALTModelCenterAtoms CenterRankExpectation BlockDiagonalGap CornerWordTransport
open PrecisionCoordinateReconstruction
open BaseRestrictionGap
open scoped BigOperators Topology Matrix.Norms.Frobenius ComplexOrder

noncomputable section
local instance : Fintype {a : Fin 3 × Fin 3 // a.1 ≠ a.2} := MatrixMachineWitness.offDiagonalFintype 3

variable (Ω : Ultrafilter ℕ)
variable (T : ℕ → Spec) (r : ℕ) (hr : 4 < r)
variable (mark : ∀ i, Mark (T i)) (dim : ℕ → ℕ)
variable (U₀ : ∀ i, JN (T i) r hr (mark i) → U (Fin (dim i)))
variable (π : ∀ i, PairRepr (D := Fin (dim i)) (T i) r hr) (hd : ∀ i, 0 < dim i)
variable (hMean : Tendsto (fun i => rootMean (T i) r hr (mark i) (U₀ i) (π i))
  (Ω : Filter ℕ) (𝓝 0))
local instance (i : ℕ) : Fintype (V1 (T i)) := actualFirstSpaceFintype T i
local instance : Nonempty Seed := Fintype.card_pos_iff.mp (by rw [seed_card]; decide)
local notation "aNeed" => actualAmplificationNeed T
local notation "aDim" => dimensions dim aNeed
local notation "aApprox" => firstApprox Ω T r hr mark dim U₀ π hd hMean
local notation "mix" => actualMixedRoot dim aNeed (GermRootCoordinates.family aApprox)
local notation "AM" i => Matrix (Fin (aDim i)) (Fin (aDim i)) ℂ

local notation "HA" => (fun i : ℕ => (Seed ⊕ GermRootCoordinates.Pairs r) × V1 (T i))

set_option maxHeartbeats 1000000 in
set_option linter.defProp false in
/-- Attach the original amplified H/auxiliary means to the supplied
live partition. The selected-center caller uses its existing
`liveProjection` as Q, without choosing or modifying any projection. -/
def actual_amplified_live_controls {Y : ℕ → Type} [∀ i, Fintype (Y i)]
    [∀ i, Nonempty (Fin (aDim i))]
    (hΩ : (Ω : Filter ℕ) ≤ atTop)
    (M : ∀ i, ALTRankAlgebraData.Data (d := Fin (aDim i)))
    (hModel : RankDataModels aDim Ω
      (reconstructionTuple dim aNeed (GermRootCoordinates.family aApprox)) M)
    (Q : ∀ i, Y i → AM i)
    (hPart : ∀ i, UniformWordProjections.Partition (Q i))
    (hne : ∀ i y, Q i y ≠ 0)
    (hMem : ∀ i y, Q i y ∈ (M i).algebra) :=
  let _ (i : ℕ) : Fintype (M i).J := (M i).fintype
  let _ (i : ℕ) : DecidableEq (M i).J := (M i).decEq
  let _ (i : ℕ) (j : (M i).J) : NeZero ((M i).mult j) := (M i).mult_pos j
  let hs := actual_germ_ambient_mean_controls aApprox
    (firstApprox_unit_nonzero Ω T r hr mark dim U₀ π hd hMean) hΩ hd M hModel
  Exists.imp (fun C HC => by
    obtain ⟨hC,β₁,β₂,hβ₁,hβ₂,_,hβ₂₀,hNear,hRev⟩ := HC
    exact And.intro hC (actual_live_mean_controls (J := fun i => (M i).J) (Y := Y) (S := HA)
      aDim (fun i => (M i).size) (fun i => (M i).mult) (fun i => (M i).transport)
      mix Ω Q hPart hne hMem C hC β₁ β₂ hβ₁ hβ₂ hβ₂₀
      (fun i X h₁ _ => hNear i X h₁) (fun i X h₁ _ hX => hRev i X h₁ hX))) hs

end
end HaltingLCS.QuadraticSelected
