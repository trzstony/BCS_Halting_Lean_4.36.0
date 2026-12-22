import ActualRoundRoots
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 3500
open scoped BigOperators
open Filter Topology

namespace HaltingLCS.LiteralTests
open Matrix Papers.LowTotalDegree.BCSHalting HaltingGroupWitness
open SlofstraSixRows (hsDistance hsDistance_triangle hsDistance_symm)
open CVYBase (Binary hsSq_nonneg)

noncomputable section
variable {ι : Type} (ω : Filter ι)
variable (T : ι → Wang.TileSet) (r : ℕ) (hr : 4 < r) (mark : ∀ n, Finset (Fin (T n).length))
variable (dim : ι → ℕ) (hd : ∀ n, 0 < dim n)

variable (U : ∀ n, JN (T n) r hr (mark n) → unitary (Matrix (Fin (dim n)) (Fin (dim n)) ℂ))

include hd in
/-- The proof can allow the tiles, coefficient spaces, dimensions, and
tuples to vary at every index. Uniform numerical constants depend only
on the fixed rank. -/
theorem round_varying_sequence
    (hMean : Tendsto (fun n => jointMean (T n) r hr (mark n) (U n)) ω (𝓝 0))
    (hMarker : ∀ᶠ n in ω, 1 / 2 ≤ hsDistance (markerRoot (T n) r hr (mark n) (U n)) 1) :
    ∃ π : ∀ n, Root r hr → Multiplicative (Binary (Dim (T n))) →*
        unitary (Matrix (Fin (dim n)) (Fin (dim n)) ℂ),
      Tendsto (fun n => ∑ s : ActualSeed (T n) r hr, (seedWeight r hr _ _ _ s : ℝ) *
        hsDistance (value (replacePublic (T n) r hr (mark n) (U n) (π n))
          (actualLiteral (T n) r hr (mark n) s)) 1 ^ 2) ω (𝓝 0) ∧
      ∀ᶠ n in ω, 1 / 4 ≤ hsDistance (replacedMarker (T n) r hr (mark n) (π n)) 1 := by
  classical
  have hh (n : ι) := by
    let : Nonempty (Fin (dim n)) := ⟨⟨0, hd n⟩⟩
    exact round_actual_roots (T n) r hr (mark n) (U n)
  choose π hπ using hh
  refine ⟨π, ?_, ?_⟩
  · have h := hMean.const_mul (4 + 100 * Fintype.card (Root r hr) * pairLossConstant r hr)
    apply squeeze_zero (fun n => Finset.sum_nonneg fun s _ => mul_nonneg
      (by exact_mod_cast (seedWeight_pos r hr _ _ _ s).le) (sq_nonneg _)) (fun n => (hπ n).1)
    simpa only [mul_zero] using h
  · have hh : Tendsto (fun n => (4 * pairLossConstant r hr) *
        jointMean (T n) r hr (mark n) (U n)) ω (𝓝 0) := by
      simpa only [mul_zero] using hMean.const_mul (4 * pairLossConstant r hr)
    have hrad : ∀ᶠ n in ω, (4 * pairLossConstant r hr) *
        jointMean (T n) r hr (mark n) (U n) < (1 / 4 : ℝ)^2 :=
      hh.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < (1 / 4 : ℝ)^2))
    filter_upwards [hMarker, hrad] with n hw hd'
    have h2 := (hπ n).2.trans_lt hd'
    have hdlt : hsDistance (markerRoot (T n) r hr (mark n) (U n))
        (replacedMarker (T n) r hr (mark n) (π n)) < 1 / 4 := by
      nlinarith only [h2, sq_nonneg (hsDistance (markerRoot (T n) r hr (mark n) (U n))
        (replacedMarker (T n) r hr (mark n) (π n)) - 1 / 4)]
    have hh := hsDistance_triangle (markerRoot (T n) r hr (mark n) (U n))
      (replacedMarker (T n) r hr (mark n) (π n)) 1
    linarith only [hdlt, hw, hh]

end
end HaltingLCS.LiteralTests

#print axioms HaltingLCS.LiteralTests.round_varying_sequence
