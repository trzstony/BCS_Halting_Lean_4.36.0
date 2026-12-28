import Papers.LowTotalDegree.BCSHalting.CVYBaseMetric
import NativeQuadraticAnalyticSelectedSpec
import NativeQuadraticAnalyticSelectedActualAmplifiedValues
import NativeQuadraticAnalyticSelectedActualSelectedBlock

set_option autoImplicit false
set_option maxHeartbeats 650000
open scoped BigOperators Topology Matrix.Norms.Frobenius

namespace HaltingLCS.QuadraticSelected
open HaltingLCS.LiteralTests
open Filter Matrix Papers.LowTotalDegree.BCSHalting HaltingGroupWitness
open HaltingLCS.AuxiliaryGap
open BaseRestrictionGap

noncomputable section
theorem distance_sq_eq {D : Type} [Fintype D] [DecidableEq D]
    (u v : unitary (Matrix D D ℂ)) :
    SlofstraSixRows.hsDistance u v ^ 2 = CVYBase.hsSq (u.val - v.val) := by
  unfold SlofstraSixRows.hsDistance CVYBase.hsSq
  rw [div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ Fintype.card D)]

variable (T : ℕ → Spec) (r : ℕ) (hr : 4 < r)
variable (mark : ∀ n, Mark (T n)) (dim need : ℕ → ℕ)
variable (U₀ : ∀ n, JN (T n) r hr (mark n) → U (Fin (dim n)))
variable (π : ∀ n, PairRepr (D := Fin (dim n)) (T n) r hr)

def actualAmplifiedAssignment (i : ℕ) :=
  decodedName (T i) r hr (mark i) (amplifiedU T r hr mark dim need U₀ i)
    (amplifiedPi T r hr dim need π i)

theorem amplified_selection_budget (i : ℕ) :
    literalGlobalBudget (T i) r hr (actualAmplifiedAssignment T r hr mark dim need U₀ π i) =
      rootMean (T i) r hr (mark i) (U₀ i) (π i) := by
  rw [← amplified_rootMean T r hr mark dim need U₀ π i]
  unfold literalGlobalBudget literalMean rootMean
  apply Finset.sum_congr rfl
  intro s _
  unfold rawDefect rootDefect actualAmplifiedAssignment
  rw [distance_sq_eq]
  rfl

theorem amplified_selection_mark (i : ℕ) :
    markerGlobal (value (actualAmplifiedAssignment T r hr mark dim need U₀ π i)
      (markerWord (T i) r hr (mark i))) =
      (SlofstraSixRows.hsDistance (replacedMarker (T i) r hr (mark i) (π i)) 1) ^ 2 := by
  rw [← amplified_marker T r hr mark dim need U₀ π i, distance_sq_eq]
  rfl

/-- The actual amplified assignment is admissible for the first center
selection. The marker tolerance is precisely the positive part of the
original squared deficit and does not grow with the amplification. -/
theorem amplified_selection_limits (l : Filter ℕ)
    (hMean : Tendsto (fun i => rootMean (T i) r hr (mark i) (U₀ i) (π i)) l (𝓝 0))
    (hMarker : Tendsto (fun i => max 0 (1 / 4 -
      (SlofstraSixRows.hsDistance (replacedMarker (T i) r hr (mark i) (π i)) 1) ^ 2)) l (𝓝 0)) :
    Tendsto (fun i => literalGlobalBudget (T i) r hr
      (actualAmplifiedAssignment T r hr mark dim need U₀ π i)) l (𝓝 0) ∧
    Tendsto (fun i => max 0 (1 / 4 - markerGlobal
      (value (actualAmplifiedAssignment T r hr mark dim need U₀ π i)
        (markerWord (T i) r hr (mark i))))) l (𝓝 0) := by
  constructor
  · exact hMean.congr (fun i => (amplified_selection_budget T r hr mark dim need U₀ π i).symm)
  · exact hMarker.congr (fun i => by rw [amplified_selection_mark])

end
end HaltingLCS.QuadraticSelected

#print axioms HaltingLCS.QuadraticSelected.amplified_selection_budget
#print axioms HaltingLCS.QuadraticSelected.amplified_selection_mark

#print axioms HaltingLCS.QuadraticSelected.amplified_selection_limits
