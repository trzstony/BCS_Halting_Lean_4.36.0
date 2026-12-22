import FinNonhaltingSequence

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open scoped BigOperators Topology Matrix.Norms.Frobenius
open Filter

namespace HaltingLCS.LiteralTests
open Matrix Papers.LowTotalDegree.BCSHalting HaltingGroupWitness
open SlofstraSixRows (hsDistance hsDistance_triangle)
open HaltingLCSExtendUniform (tendsto_of_sq_bound)

noncomputable section
variable {ι : Type} (ω : Filter ι)
variable (T : ι → Wang.TileSet) (r : ℕ) (hr : 4 < r)
variable (mark : ∀ n, Finset (Fin (T n).length)) (dim : ι → ℕ)
variable (hd : ∀ n, 0 < dim n)
variable (U : ∀ n, JN (T n) r hr (mark n) → unitary (Matrix (Fin (dim n)) (Fin (dim n)) ℂ))

include hd in
/-- Keep the vanishing marker deviation, not only a fixed weak lower
bound. Step 5 uses the limiting squared norm 1/4 before selection. -/
theorem round_varying_with_marked_deficit
    (hMean : Tendsto (fun n => jointMean (T n) r hr (mark n) (U n)) ω (𝓝 0))
    (hMarker : ∀ᶠ n in ω, 1 / 2 ≤ hsDistance (markerRoot (T n) r hr (mark n) (U n)) 1) :
    ∃ π : ∀ n, PairRepr (D := Fin (dim n)) (T n) r hr,
      Tendsto (fun n => ∑ s : ActualSeed (T n) r hr, (seedWeight r hr _ _ _ s : ℝ) *
        hsDistance (value (replacePublic (T n) r hr (mark n) (U n) (π n))
          (actualLiteral (T n) r hr (mark n) s)) 1 ^ 2) ω (𝓝 0) ∧
      Tendsto (fun n => max 0 (1 / 4 -
        hsDistance (replacedMarker (T n) r hr (mark n) (π n)) 1 ^ 2)) ω (𝓝 0) := by
  classical
  have hpoint (n : ι) := by
    let : Nonempty (Fin (dim n)) := ⟨⟨0, hd n⟩⟩
    exact round_actual_roots (T n) r hr (mark n) (U n)
  choose π hπ using hpoint
  refine ⟨π, ?_, ?_⟩
  · have hg := hMean.const_mul (4 + 100 * Fintype.card (Root r hr) * pairLossConstant r hr)
    apply squeeze_zero (fun n => Finset.sum_nonneg fun s _ =>
      mul_nonneg (by exact_mod_cast (seedWeight_pos r hr _ _ _ s).le) (sq_nonneg _))
      (fun n => (hπ n).1)
    simpa only [mul_zero] using hg
  let η := fun n => hsDistance (markerRoot (T n) r hr (mark n) (U n))
    (replacedMarker (T n) r hr (mark n) (π n))
  have hη : Tendsto η ω (𝓝 0) := tendsto_of_sq_bound
    (fun n => TracialUnitaryQuotient.distance_nonneg _ _) (fun n => (hπ n).2)
    (by simpa only [mul_zero] using hMean.const_mul (4 * pairLossConstant r hr))
  apply squeeze_zero' (Eventually.of_forall fun _ => le_max_left _ _) ?_ hη
  filter_upwards [hMarker] with n hn
  apply max_le (TracialUnitaryQuotient.distance_nonneg _ _)
  let b := hsDistance (replacedMarker (T n) r hr (mark n) (π n)) 1
  have ht := hsDistance_triangle (markerRoot (T n) r hr (mark n) (U n))
    (replacedMarker (T n) r hr (mark n) (π n)) 1
  change 1 / 4 - b ^ 2 ≤ η n
  change hsDistance (markerRoot (T n) r hr (mark n) (U n)) 1 ≤ η n + b at ht
  nlinarith only [hn, ht, sq_nonneg (b - 1 / 2)]

end
end HaltingLCS.LiteralTests

#print axioms HaltingLCS.LiteralTests.round_varying_with_marked_deficit
