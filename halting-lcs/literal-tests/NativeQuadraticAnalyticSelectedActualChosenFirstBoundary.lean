import NativeQuadraticAnalyticSelectedSpec
import NativeQuadraticAnalyticSelectedActualAmplifiedV1Boundary
import NativeQuadraticAnalyticSelectedActualSelectedWithPermutation

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3600
open scoped BigOperators Topology Matrix.Norms.Frobenius ComplexOrder

namespace HaltingLCS.QuadraticSelected
open HaltingLCS.LiteralTests
open Filter Matrix Papers.LowTotalDegree.BCSHalting
open HaltingLCS.AuxiliaryGap HaltingLCS.DetectingSupport
open HaltingLCS.ActualSelectedBlock HaltingLCS.ActualCornerErrors
open HaltingLCS.AuxiliaryGap.GermALTCenterPartition HaltingLCS.CenterWalk
open HaltingLCSCornerBoundary CenterSignRounding CenterPartitionSupport
open CenterMarkovBoundary CenterMarkovNormalized WeightedAlmostErgodic
open BaseRestrictionGap

noncomputable section
local instance : Fintype {a : Fin 3 × Fin 3 // a.1 ≠ a.2} := MatrixMachineWitness.offDiagonalFintype 3
variable (Ω : Ultrafilter ℕ)
variable (T : ℕ → Spec) (r : ℕ) (hr : 4 < r)
variable (mark : ∀ i, Mark (T i)) (dim : ℕ → ℕ)
variable (U₀ : ∀ i, JN (T i) r hr (mark i) → U (Fin (dim i)))
variable (π : ∀ i, PairRepr (D := Fin (dim i)) (T i) r hr) (hd : ∀ i, 0 < dim i)
variable (hMean : Tendsto (fun i => rootMean (T i) r hr (mark i) (U₀ i) (π i)) (Ω : Filter ℕ) (𝓝 0))

local instance (i : ℕ) : Fintype (V1 (T i)) := actualFirstSpaceFintype T i
local instance : Nonempty Seed := Fintype.card_pos_iff.mp (by rw [seed_card]; decide)
local notation "need₀" => actualAmplificationNeed T
local notation "d₀" => dimensions dim (actualAmplificationNeed T)
local notation "walk" => actualAmplifiedFirstWalk Ω T r hr mark dim U₀ π hd hMean
local notation "mix" => actualMixedRoot dim (actualAmplificationNeed T)
  (GermRootCoordinates.family (firstApprox Ω T r hr mark dim U₀ π hd hMean))

variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable [∀ i, Nonempty (Fin (dimensions dim (actualAmplificationNeed T) i))]
  [Nonempty (GermFirstBlock.FirstPairs r)]
variable (A : ∀ i, Atoms (J i) (Fin (dimensions dim (actualAmplificationNeed T) i)))
variable (hA : ∀ i j, (A i).p j ≠ 0) {κ : ℝ}
variable (D : ActualCenterConclusion (J₀ := J) (dim := dimensions dim (actualAmplificationNeed T))
  (S₀ := fun i => GermFirstBlock.FirstPairs r × V1 (T i)) A
  (actualAmplifiedFirstWalk Ω T r hr mark dim U₀ π hd hMean) hA Ω (κ := κ))
variable (y : ∀ i, LiveLabel A (actualAmplifiedFirstWalk Ω T r hr mark dim U₀ π hd hMean) hA Ω D i)

local notation "Q" => fun i => liveProjection A walk hA Ω D i (y i)
local notation "V" => actualAmplifiedAssignment T r hr mark dim (actualAmplificationNeed T) U₀ π

theorem liveCut_trace_pos (i : ℕ) :
    0 < (liveProjection A walk hA Ω D i (y i)).trace.re := by
  have h := partition_mass_pos (livePartition A walk hA Ω D i) (y i) (y i).property
  change 0 < (liveProjection A walk hA Ω D i (y i)).trace.re / (Fintype.card (Fin (d₀ i)) : ℝ) at h
  exact ((div_pos_iff.mp h).resolve_right (fun h => not_lt_of_ge (by positivity) h.2)).1

theorem liveCut_letter_coords (i : ℕ) : Nonempty (CornerBasisTransfer.CornerCoordinates (Q i)) := by
  have hp := livePartition A walk hA Ω D i
  exact CornerBasisTransfer.exists_basis _ (hp.pos (y i)).isHermitian (hp.idem (y i)) (y i).property

/-- Apply the actual first-degree estimate to the exact live fiber
chosen by the expense-minimizing marker argument. -/
theorem actual_chosen_first_boundary
    (hLeak : Tendsto (fun i => localLeakage (mix i) (Q i)) (Ω : Filter ℕ) (𝓝 0))
    (hExit : Tendsto (fun i => actualBoundary A walk hA Ω D i (y i).val /
      cutMass (μ (A i)) (WeightedPartitionVarianceSum.bits (D.label i) (y i).val))
      (Ω : Filter ℕ) (𝓝 0)) :
    ∃ α : ℕ → ℝ, Tendsto α (Ω : Filter ℕ) (𝓝 0) ∧ (∀ i, 0 ≤ α i) ∧
      ∀ i (p : Root r hr) (a : V1 (T i)),
        boundary (Q i) ‖Q i‖ (V i (.root p.val.1 p.val.2 p.property (firstInclude (T i) a).val)) ≤ α i := by
  let B (i : ℕ) := WeightedPartitionVarianceSum.bits (D.label i) (y i).val
  have hQ (i : ℕ) : Q i = cutProj (A i) (B i) := rfl
  have htr (i : ℕ) : 0 < (cutProj (A i) (B i)).trace.re := by rw [← hQ i]; exact liveCut_trace_pos Ω T r hr mark dim U₀ π hd hMean A hA D y i
  have hl : Tendsto (fun i => localLeakage (mix i) (cutProj (A i) (B i))) (Ω : Filter ℕ) (𝓝 0) :=
    hLeak.congr (fun i => congrArg (localLeakage (mix i)) (hQ i))
  obtain ⟨α,ha,hn,hb⟩ := actual_selected_v1_uniform Ω T r hr mark dim U₀ π hd hMean A B htr hl hExit
  exact ⟨α,ha,hn,fun i p a => by rw [hQ i]; exact hb i p a⟩

end
end HaltingLCS.QuadraticSelected

#print axioms HaltingLCS.QuadraticSelected.actual_chosen_first_boundary
