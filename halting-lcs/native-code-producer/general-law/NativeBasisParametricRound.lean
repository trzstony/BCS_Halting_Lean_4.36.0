import NativeBasisParametricReplacement

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 3200
open scoped BigOperators Matrix.Norms.Frobenius

/-! Basis-compatible joint rounding with marker control. -/
namespace HaltingLCS.NativeBasisParametricJoint

open Matrix
open Papers.LowTotalDegree.BCSHalting HaltingGroupWitness CVY
open CVYBase (Binary hsSq hsSq_nonneg)
open CVYFullRelatorAveraging (occurrences)
open SlofstraSixRows (hsDistance)
open CVY.Weighted
open HaltingLCS.NativeBasisParametricFive
open HaltingLCS.LiteralTests (Root distance_sq_eq joined_mean_eq)

noncomputable section
variable {T : Wang.TileSet} {r : ℕ} {hr : 4 < r}
variable (R : PairRegistry T r hr) (B : Bases T)
variable (hR : ∀ q, HasRationalMass (R.law q))
variable (literal : Trial B r hr → Word (PublicName R))
variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]

theorem round_parametric_roots
    (U : JointName R → unitary (Matrix D D ℂ))
    (hLit : ∀ a, rename (publicInterpret R) (literal a) = word B r hr a)
    (hLoad : ∀ q j, publicLoad R B literal (.inr ⟨q,j⟩) ≤ 10 * (R.law q j).toReal)
    (marks : Finset (Fin T.length))
    (j : Fin (R.width (HaltingLCS.LiteralTests.markerPair r hr)))
    (hj : R.label (HaltingLCS.LiteralTests.markerPair r hr) j =
      HaltingLCS.LiteralTests.firstInclude T (HaltingLCS.DetectingSupport.literalMarker marks))
    (hjMass : (1/4 : ℝ) ≤ (R.law (HaltingLCS.LiteralTests.markerPair r hr) j).toReal) :
    ∃ π : Root r hr → Multiplicative (Binary R.codeDim) →* unitary (Matrix D D ℂ),
      let C := HaltingLCS.LiteralTests.pairLossConstant r hr
      HaltingLCS.NativeBasisParametricAnalytic.rootMean T r hr (tableAssignment R U)
        (analysisRepr R π) B ≤ (4 + 100 * Fintype.card (Root r hr) * C) * jointMean R B hR literal U ∧
      hsDistance (U (.inl (.inr ⟨HaltingLCS.LiteralTests.markerPair r hr,j⟩)))
        (HaltingLCS.LiteralTests.replacedMarker T r hr marks (analysisRepr R π)) ^ 2 ≤
        (4 * C) * jointMean R B hR literal U := by
  classical
  choose π hπ using actual_pair_stability R B hR literal U
  let C := HaltingLCS.LiteralTests.pairLossConstant r hr
  have H (q : Root r hr) : bitRealExpect (R.law q) (labelCost R U π q) ≤ C * jointMean R B hR literal U :=
    hπ q
  refine ⟨π, ?_, ?_⟩
  · have hs := Finset.sum_le_sum (fun q (_ : q ∈ Finset.univ) => H q)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
    have hscale := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 100)
    apply (parametric_replacement R B hR literal U π hLit hLoad).trans
    calc
      _ ≤ 4 * jointMean R B hR literal U + 100 *
          ((Fintype.card (Root r hr) : ℝ) * (C * jointMean R B hR literal U)) :=
        add_le_add (le_refl _) hscale
      _ = _ := by ring
  · let q := HaltingLCS.LiteralTests.markerPair r hr
    rw [default_marker_eq R marks π j hj, distance_sq_eq]
    change labelCost R U π q j ≤ _
    have hn : 0 ≤ labelCost R U π q j := hsSq_nonneg _
    have hsmall := mul_le_mul_of_nonneg_right hjMass hn
    have hlarge : (R.law q j).toReal * labelCost R U π q j ≤ bitRealExpect (R.law q) (labelCost R U π q) := by
      unfold bitRealExpect
      have hterms (i : Fin (R.width q)) (_ : i ∈ Finset.univ) :
          0 ≤ (R.law q i).toReal * labelCost R U π q i :=
        mul_nonneg ENNReal.toReal_nonneg (show 0 ≤ labelCost R U π q i from hsSq_nonneg _)
      exact Finset.single_le_sum (f := fun i => (R.law q i).toReal * labelCost R U π q i)
        hterms (Finset.mem_univ j)
    have hh := (hsmall.trans hlarge).trans (H q)
    have hm (x : ℝ) : x = 4 * ((1/4 : ℝ) * x) := by ring
    have hc (x y : ℝ) : 4 * (x*y) = (4*x)*y := by ring
    calc
      _ = 4 * ((1/4 : ℝ) * labelCost R U π q j) := hm _
      _ ≤ 4 * (C * jointMean R B hR literal U) := mul_le_mul_of_nonneg_left hh (by norm_num)
      _ = _ := hc _ _

end
end HaltingLCS.NativeBasisParametricJoint

#print axioms HaltingLCS.NativeBasisParametricJoint.round_parametric_roots
