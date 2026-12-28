import NativeQuadraticAnalyticRound
import Mathlib.Analysis.SpecificLimits.Basic

/-! Uniform rounding in varying coefficient spaces. Neither the number
of tiles nor dimension of the underlying binary spaces or representations
is bounded. Constants depend only on the fixed rank. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
open scoped BigOperators
open Filter Topology
namespace HaltingLCS.NativeQuadraticAnalytic

open Matrix Papers.LowTotalDegree.BCSHalting HaltingGroupWitness
open HaltingLCSExtendSplits HaltingLCSRootWords HaltingLCSExtendTable
open HaltingLCS.LiteralTests HaltingLCS.DetectingSupport CVY.Weighted
open SlofstraSixRows (hsDistance hsDistance_triangle hsDistance_symm)

noncomputable section
variable {ι : Type} (ω : Filter ι) (A : ι → Type) (r : ℕ) (hr : 4 < r)
variable (R : ∀ n, Rel (A n))
variable (reg : ∀ n, PairRegistry (A n) r hr)
variable (B : ∀ n, Bases (A n) (R n))
variable (lit : ∀ n, Trial (B n) r hr → Word (PublicName (reg n)))
variable (rat : ∀ n q, HasRationalMass ((reg n).law q))
variable (dim : ι → ℕ) (hd : ∀ n, 0 < dim n)
variable (U : ∀ n, JointName (reg n) → unitary (Matrix (Fin (dim n)) (Fin (dim n)) ℂ))
variable (qₘ : Root r hr) (jₘ : ∀ n, Fin ((reg n).width qₘ))

include hd in
theorem round_generic_varying_sequence
    (hLoad : ∀ n, LoadBound (reg n) (B n) (lit n))
    (hLit : ∀ n a, rename (publicInterpret (reg n)) (lit n a) = word (B n) r hr a)
    (hMass : ∀ n, 1/4 ≤ ((reg n).law qₘ (jₘ n)).toReal)
    (hMean : Tendsto (fun n => ticketMean (reg n) (B n) (lit n) (rat n) (U n)) ω (𝓝 0))
    (hMarker : ∀ᶠ n in ω, 1/2 ≤ hsDistance (U n (.inl (.inr ⟨qₘ,jₘ n⟩))) 1) :
    ∃ π : ∀ n, PairRepr (D := Fin (dim n)) (A n) r hr,
      Tendsto (fun n => rootMean (A n) (R n) r hr
        (fun g => U n (.inl (.inl g))) (π n) (B n)) ω (𝓝 0) ∧
      (∀ᶠ n in ω, 1/4 ≤ hsDistance
        (rootValue (A n) r hr (π n) qₘ ((reg n).label qₘ (jₘ n))) 1) ∧
      Tendsto (fun n => max 0 (1/4 - hsDistance
        (rootValue (A n) r hr (π n) qₘ ((reg n).label qₘ (jₘ n))) 1 ^ 2)) ω (𝓝 0) := by
  classical
  have hh (n : ι) := by
    let : Nonempty (Fin (dim n)) := ⟨⟨0,hd n⟩⟩
    exact round_roots (reg n) (B n) (lit n) (rat n) (U n)
      (hLoad n) (hLit n) qₘ (jₘ n) (hMass n)
  choose π hπ using hh
  refine ⟨π,?_,?_,?_⟩
  · have h := hMean.const_mul
      (4 + 100 * Fintype.card (Root r hr) * lossConstant (r := r) (hr := hr))
    apply squeeze_zero (fun n => Finset.sum_nonneg fun s _ => mul_nonneg
      (by exact_mod_cast (weight_pos (B n) r hr s).le) (sq_nonneg _))
      (fun n => (hπ n).1)
    simpa only [mul_zero] using h
  · have hh : Tendsto (fun n => (4 * lossConstant (r := r) (hr := hr)) *
        ticketMean (reg n) (B n) (lit n) (rat n) (U n)) ω (𝓝 0) := by
      simpa only [mul_zero] using hMean.const_mul (4 * lossConstant (r := r) (hr := hr))
    have hrad : ∀ᶠ n in ω, (4 * lossConstant (r := r) (hr := hr)) *
        ticketMean (reg n) (B n) (lit n) (rat n) (U n) < (1/4:ℝ)^2 :=
      hh.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < (1/4:ℝ)^2))
    filter_upwards [hMarker,hrad] with n hw hrad'
    let old := U n (.inl (.inr ⟨qₘ,jₘ n⟩))
    let new := rootValue (A n) r hr (π n) qₘ ((reg n).label qₘ (jₘ n))
    have h2 : hsDistance old new ^ 2 < (1/4:ℝ)^2 := (hπ n).2.trans_lt hrad'
    have hdlt : hsDistance old new < 1/4 := by
      nlinarith only [h2,sq_nonneg (hsDistance old new - 1/4)]
    have ht := hsDistance_triangle old new 1
    change 1/2 ≤ hsDistance old 1 at hw
    change 1/4 ≤ hsDistance new 1
    linarith only [hdlt,hw,ht]
  · let X (n : ι) := U n (.inl (.inr ⟨qₘ,jₘ n⟩))
    let Y (n : ι) := rootValue (A n) r hr (π n) qₘ ((reg n).label qₘ (jₘ n))
    let η (n : ι) := hsDistance (X n) (Y n)
    have hb : Tendsto (fun n => (4 * lossConstant (r := r) (hr := hr)) *
        ticketMean (reg n) (B n) (lit n) (rat n) (U n)) ω (𝓝 0) := by
      simpa only [mul_zero] using hMean.const_mul (4 * lossConstant (r := r) (hr := hr))
    have hη : Tendsto η ω (𝓝 0) :=
      HaltingLCSExtendUniform.tendsto_of_sq_bound
        (fun n => TracialUnitaryQuotient.distance_nonneg (X n) (Y n))
        (fun n => (hπ n).2) hb
    change Tendsto (fun n => max 0 (1/4 - hsDistance (Y n) 1 ^ 2)) ω (𝓝 0)
    apply squeeze_zero' (Eventually.of_forall fun _ => le_max_left _ _) ?_ hη
    filter_upwards [hMarker] with n hw
    apply max_le (TracialUnitaryQuotient.distance_nonneg (X n) (Y n))
    let b := hsDistance (Y n) 1
    have ht := hsDistance_triangle (X n) (Y n) 1
    change 1/4 - b^2 ≤ η n
    change hsDistance (X n) 1 ≤ η n + b at ht
    change 1/2 ≤ hsDistance (X n) 1 at hw
    nlinarith only [hw, ht, sq_nonneg (b-1/2)]

end
end HaltingLCS.NativeQuadraticAnalytic

#print axioms HaltingLCS.NativeQuadraticAnalytic.round_generic_varying_sequence
