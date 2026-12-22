import NativeUniformSeparation
import FinNonhaltingSequence

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
open scoped BigOperators Matrix.Norms.Frobenius

/-! Reindex the witness matrix dimension, never its native law or its
tagged joint words. This permits arbitrary finite row-solution indices. -/
namespace HaltingLCS.NativeBasisParametricJoint

open Matrix Turing Papers.LowTotalDegree.BCSHalting HaltingGroupWitness
open HaltingLCS.NormalizedTiling HaltingLCS.DesignatedCorner
open HaltingLCS.LiteralTests (Root markerPair monoidHom_value distance_sq_eq)
open TracialIndexReindex
open SlofstraSixRows (hsDistance)

noncomputable section

variable {T : Wang.TileSet} {r : ℕ} {hr : 4 < r} {marks : Finset (Fin T.length)}
variable (A : NativeLiteralLaw T r hr marks)
variable {D E : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable (U : JointName A.registry → unitary (Matrix D D ℂ))

/-- Exact invariance of the actual native joined support mean under
matrix index transport. All original weights and labels are unchanged. -/
theorem native_jointMean_reindex (e : D ≃ E) :
    jointMean A.registry A.bases A.rational A.literal (unitaryReindex e ∘ U) =
      jointMean A.registry A.bases A.rational A.literal U := by
  rw [jointMean_eq, jointMean_eq]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  let w := jointWord A.registry A.bases A.literal a
  change CVYBase.hsSq ((value (unitaryReindex e ∘ U) w).val - (1 : BaseRestrictionGap.U E).val) =
    CVYBase.hsSq ((value U w).val - (1 : BaseRestrictionGap.U D).val)
  rw [← distance_sq_eq, ← distance_sq_eq, monoidHom_value]
  have h := hsDistance_reindex e (value U w) 1
  rw [map_one] at h
  rw [h]

theorem native_marker_distance_reindex (e : D ≃ E) :
    hsDistance ((unitaryReindex e ∘ U) (.inl (.inr ⟨markerPair r hr,A.markIndex⟩))) 1 =
      hsDistance (U (.inl (.inr ⟨markerPair r hr,A.markIndex⟩))) 1 := by
  have h := hsDistance_reindex e (U (.inl (.inr ⟨markerPair r hr,A.markIndex⟩))) 1
  rwa [map_one] at h

variable [Nonempty D]

def bodyFromNativeAssignment
    (hMarker : 1/2 ≤ hsDistance (U (.inl (.inr ⟨markerPair r hr,A.markIndex⟩))) 1) :
    NativeMarkedBody T r hr marks where
  law := A
  dim := Fintype.card D
  dim_pos := Fintype.card_pos
  assign := unitaryReindex (Fintype.equivFin D) ∘ U
  marker := (native_marker_distance_reindex A U (Fintype.equivFin D)).symm ▸ hMarker

theorem bodyFromNativeAssignment_defect
    (hMarker : 1/2 ≤ hsDistance (U (.inl (.inr ⟨markerPair r hr,A.markIndex⟩))) 1) :
    (bodyFromNativeAssignment A U hMarker).defect = jointMean A.registry A.bases A.rational A.literal U :=
  native_jointMean_reindex A U (Fintype.equivFin D)

theorem uniform_native_nonhalting_on_finite_indices
    (hRank : 10^(12 : ℕ) ≤ r) (hPeriodic : RoundedPeriodicTransfer r hr) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {Γ Λ D₀ : Type} [Inhabited Γ] [Inhabited Λ]
        [DecidableEq Γ] [DecidableEq Λ] [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
        [Fintype D₀] [DecidableEq D₀] [Nonempty D₀]
        (M : TM0.Machine Γ Λ) (input : List Γ), ¬ (TM0.eval M input).Dom →
        ∀ (law : NativeLiteralLaw (compiledTiles M input) r hr (compiledMarks M input))
          (u : JointName law.registry → unitary (Matrix D₀ D₀ ℂ)),
          1/2 ≤ hsDistance (u (.inl (.inr ⟨markerPair r hr,law.markIndex⟩))) 1 →
          δ ≤ jointMean law.registry law.bases law.rational law.literal u := by
  obtain ⟨δ,hδ,hSep⟩ := uniform_native_nonhalting_separation hRank hPeriodic
  refine ⟨δ,hδ,?_⟩
  intro Γ Λ D₀ _ _ _ _ _ _ _ _ _ _ _ M input hn law u hM
  let b := bodyFromNativeAssignment law u hM
  rw [← bodyFromNativeAssignment_defect law u hM]
  exact hSep M input hn b

end
end HaltingLCS.NativeBasisParametricJoint

#print axioms HaltingLCS.NativeBasisParametricJoint.native_jointMean_reindex
#print axioms HaltingLCS.NativeBasisParametricJoint.uniform_native_nonhalting_on_finite_indices
