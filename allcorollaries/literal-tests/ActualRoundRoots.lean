import ActualReplacement
import AdjoinedControl

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000
open scoped BigOperators Matrix.Norms.Frobenius

namespace HaltingLCS.LiteralTests
open Matrix Papers.LowTotalDegree.BCSHalting HaltingGroupWitness
open HaltingLCSExtendSplits HaltingLCSRootWords HaltingLCS.DetectingSupport
open SlofstraSixRows (hsDistance hsDistance_triangle hsDistance_symm)
open CVYBase (Binary hsSq)
open CVY

noncomputable section
variable (T : Wang.TileSet) (r : ℕ) (hr : 4 < r) (mark : Finset (Fin T.length))
variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]

def pairLossConstant : ℝ :=
  HaltingLCSCodePresentation.absoluteConstant * (2 * Fintype.card (Root r hr))

theorem pairLossConstant_nonneg : 0 ≤ pairLossConstant r hr :=
  mul_nonneg HaltingLCSCodePresentation.absoluteConstant_nonneg (by positivity)

def markerLabel : Label T r hr mark (markerPair r hr) :=
  ⟨(literalMarker mark).val, marker_mem_labels T r hr mark (markerPair r hr) rfl⟩

theorem markerLabel_adjoined :
    markerLabel T r hr mark ∈ adjoinedLabels T r hr mark (markerPair r hr) := by
  classical
  unfold adjoinedLabels
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _, by simp [markerLabel, adjoinedCoeffs, markerPair]⟩

def markerRoot (U : JN T r hr mark → unitary (Matrix D D ℂ)) :
    unitary (Matrix D D ℂ) :=
  value U (actualJointMarker T r hr mark)

def replacedMarker (π : Root r hr → Multiplicative (Binary (Dim T)) →* unitary (Matrix D D ℂ)) :
    unitary (Matrix D D ℂ) :=
  π (markerPair r hr) (Multiplicative.ofAdd ((coefficientCoordinates T)
    (coefficientLabel T r hr mark (markerPair r hr) (markerLabel T r hr mark))))

omit [Nonempty D] in
theorem markerRoot_id (U : JN T r hr mark → unitary (Matrix D D ℂ)) :
    markerRoot T r hr mark U =
      U (.inl (.inr ⟨markerPair r hr, (registryIndex T r hr mark _).symm (markerLabel T r hr mark)⟩)) := by
  simp [markerRoot, actualJointMarker, actualPublicMarker, publicRoot, rename,
    markerLabel, value, HaltingConjugacyWords.eval]

omit [Nonempty D] in
theorem replacedMarker_id
    (π : Root r hr → Multiplicative (Binary (Dim T)) →* unitary (Matrix D D ℂ)) :
    replacedMarker T r hr mark π = π (markerPair r hr)
      (Multiplicative.ofAdd (codeVector (ExactRegistry T r hr mark) (markerPair r hr)
        ((registryIndex T r hr mark _).symm (markerLabel T r hr mark)))) := by
  have h := (registryIndex T r hr mark (markerPair r hr)).apply_symm_apply (markerLabel T r hr mark)
  unfold replacedMarker codeVector
  apply congrArg (fun a : V2 T => π (markerPair r hr) (Multiplicative.ofAdd (coefficientCoordinates T a)))
  change coefficientLabel T r hr mark _ (markerLabel T r hr mark) =
    coefficientLabel T r hr mark _ ((registryIndex T r hr mark _)
      ((registryIndex T r hr mark _).symm (markerLabel T r hr mark)))
  rw [h]

theorem round_actual_roots (U : JN T r hr mark → unitary (Matrix D D ℂ)) :
    ∃ π : Root r hr → Multiplicative (Binary (Dim T)) →* unitary (Matrix D D ℂ),
      (∑ s : ActualSeed T r hr, (seedWeight r hr _ _ _ s : ℝ) *
        hsDistance (value (replacePublic T r hr mark U π) (actualLiteral T r hr mark s)) 1 ^ 2) ≤
        (4 + 100 * Fintype.card (Root r hr) * pairLossConstant r hr) * jointMean T r hr mark U ∧
      hsDistance (markerRoot T r hr mark U) (replacedMarker T r hr mark π) ^ 2 ≤
        (4 * pairLossConstant r hr) * jointMean T r hr mark U := by
  classical
  choose π hπ using actual_pair_stability T r hr mark U
  have h (q : Root r hr) :
      bitRealExpect ((ExactRegistry T r hr mark).law q) (labelCost T r hr mark U π q) ≤
        pairLossConstant r hr * jointMean T r hr mark U := hπ q
  refine ⟨π, ?_, ?_⟩
  · have hsum := Finset.sum_le_sum (fun q (_ : q ∈ Finset.univ) => h q)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hscale := mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 100)
    apply (actual_five_replacement T r hr mark U π).trans
    calc
      _ ≤ 4 * jointMean T r hr mark U + 100 *
          ((Fintype.card (Root r hr) : ℝ) * (pairLossConstant r hr * jointMean T r hr mark U)) :=
        add_le_add (le_refl _) hscale
      _ = _ := by ring
  · let q := markerPair r hr
    let a := markerLabel T r hr mark
    have hh := adjoined_cost_le T r hr mark q (labelCost T r hr mark U π q)
      (fun j => CVYBase.hsSq_nonneg _) a (markerLabel_adjoined T r hr mark)
    have he : hsDistance (markerRoot T r hr mark U) (replacedMarker T r hr mark π) ^ 2 =
        labelCost T r hr mark U π q ((registryIndex T r hr mark q).symm a) := by
      rw [markerRoot_id, replacedMarker_id, distance_sq_eq]
      rfl
    rw [he]
    exact (hh.trans (mul_le_mul_of_nonneg_left (h q) (by norm_num))).trans_eq (by ring)

end
end HaltingLCS.LiteralTests

#print axioms HaltingLCS.LiteralTests.round_actual_roots
