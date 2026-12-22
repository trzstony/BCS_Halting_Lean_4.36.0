import ActualPolarWords

set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped Topology Matrix.Norms.Frobenius

namespace HaltingLCS.ActualCornerErrors
open Filter Matrix Papers.LowTotalDegree.BCSHalting
open BaseRestrictionGap CornerBasisTransfer CornerWordTransport HaltingLCSCornerBoundary
open SlofstraSixRows PolarCornerBothSides

noncomputable section
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n ℂ

/-- A canonical polar choice depends only on the ambient unitary and
projection, so it can be applied to repeated signed test occurrences. -/
def chosenPolar (Q : M) (hQ : Q.IsHermitian) (hQQ : Q*Q = Q) (U : U n) : CornerUnitary Q :=
  Classical.choose (exists_both_errors U Q hQ hQQ)

theorem chosenPolar_error (Q : M) (hQ : Q.IsHermitian) (hQQ : Q*Q = Q) (U : U n) :
    ‖U.val * Q - (chosenPolar Q hQ hQQ U).val‖ / ‖Q‖ ≤ boundary Q ‖Q‖ U := by
  have hs := (Classical.choose_spec (exists_both_errors U Q hQ hQQ)).1
  exact div_le_div_of_nonneg_right
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs) (norm_nonneg _)

/-- Different polar choices for the same ambient label induce the
same limiting root if their normalized column edits tend to zero. -/
theorem polar_distance_edits {Q : M} (hQ : Q.IsHermitian) (hQQ : Q*Q = Q) (hne : Q ≠ 0)
    (B : CornerCoordinates Q) (U : U n) (V W : CornerUnitary Q) :
    hsDistance (cornerUnitary B V) (cornerUnitary B W) ≤
      ‖U.val * Q - V.val‖ / ‖Q‖ + ‖U.val * Q - W.val‖ / ‖Q‖ := by
  rw [relative_corner_distance hQ hQQ hne, ← add_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  simpa only [dist_eq_norm,norm_sub_rev (V.val) (U.val*Q)] using dist_triangle V.val (U.val * Q) W.val

theorem polar_same_germ {ι : Type} (ω : Filter ι)
    (dim : ι → ℕ) (Q : ∀ i, Matrix (Fin (dim i)) (Fin (dim i)) ℂ)
    (hQ : ∀ i, (Q i).IsHermitian) (hQQ : ∀ i, Q i*Q i = Q i)
    (hne : ∀ i, Q i ≠ 0) (B : ∀ i, CornerCoordinates (Q i))
    (U : ∀ i, U (Fin (dim i))) (V W : ∀ i, CornerUnitary (Q i))
    (v w : ι → ℝ) (hv : Tendsto v ω (𝓝 0)) (hw : Tendsto w ω (𝓝 0))
    (hV : ∀ i, ‖(U i).val * Q i - (V i).val‖ / ‖Q i‖ ≤ v i)
    (hW : ∀ i, ‖(U i).val * Q i - (W i).val‖ / ‖Q i‖ ≤ w i) :
    TracialUnitaryQuotient.q ω (fun i => rank (B i)) (fun i => cornerUnitary (B i) (V i)) =
      TracialUnitaryQuotient.q ω (fun i => rank (B i)) (fun i => cornerUnitary (B i) (W i)) := by
  apply (TracialUnitaryQuotient.q_eq_iff ω _ _ _).mpr
  have hu : Tendsto (fun i => v i + w i) ω (𝓝 0) := by simpa only [zero_add] using hv.add hw
  refine squeeze_zero (fun _ => TracialUnitaryQuotient.distance_nonneg _ _) (fun i => ?_) hu
  exact (polar_distance_edits (hQ i) (hQQ i) (hne i) (B i) (U i) (V i) (W i)).trans
    (add_le_add (hV i) (hW i))

end
end HaltingLCS.ActualCornerErrors

#print axioms HaltingLCS.ActualCornerErrors.chosenPolar_error
#print axioms HaltingLCS.ActualCornerErrors.polar_same_germ
