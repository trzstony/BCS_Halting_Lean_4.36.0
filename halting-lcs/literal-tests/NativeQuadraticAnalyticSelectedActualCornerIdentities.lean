import NativeQuadraticAnalyticSelectedSpec
import NativeQuadraticAnalyticSelectedActualSecondTableGerm
import NativeQuadraticAnalyticSelectedActualSelectedRelations
import NativeQuadraticAnalyticSelectedActualFirstIdentities
import NativeQuadraticAnalyticSelectedActualCornerMarker
import NativeQuadraticAnalyticSelectedActualSecondRootUpgrade

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 3500
open scoped BigOperators Topology Matrix.Norms.Frobenius

namespace HaltingLCS.QuadraticSelected
open HaltingLCS.ActualCornerErrors
open HaltingLCS.LiteralTests
open Filter Matrix Papers.LowTotalDegree.BCSHalting
open HaltingLCSExtendSplits HaltingLCSExtendCornerGerm HaltingLCSExtendTraceGerm HaltingLCSExtendGerm
open BaseRestrictionGap CornerBasisTransfer CornerWordTransport HaltingLCSCornerBoundary
open SlofstraSixRows HaltingLCSRootWords HaltingLCS.LiteralTests
open HaltingGroupWitness (value)

noncomputable section
variable (ω : Filter ℕ) (T : ℕ → Spec) (r : ℕ) (hr : 4 < r) (dim : ℕ → ℕ)
variable (Q : ∀ n, Matrix (Fin (dim n)) (Fin (dim n)) ℂ)
variable (hQ : ∀ n, (Q n).IsHermitian) (hQQ : ∀ n, Q n*Q n = Q n)
variable (hne : ∀ n, Q n ≠ 0) (B : ∀ n, CornerCoordinates (Q n))
variable (V : ∀ n, Names (T n) r hr → U (Fin (dim n)))
variable (P : ∀ n, Names (T n) r hr → CornerUnitary (Q n))
variable (ε : ℕ → ℝ) (hε : Tendsto ε ω (𝓝 0)) (hε0 : ∀ i, 0 ≤ ε i)
variable (hpol : ∀ i a, ‖(V i a).val * Q i - (P i a).val‖ / ‖Q i‖ ≤ ε i)
def rootPolars (i : ℕ) (p : Root r hr) (a : V2 (T i)) : CornerUnitary (Q i) :=
  P i (.root p.val.1 p.val.2 p.property a.val)

include hQ hQQ hne hε hε0 hpol in
theorem literal_selected_root_compatible
    (β : ℕ → ℝ) (hβ : Tendsto β ω (𝓝 0)) (hβ0 : ∀ i, 0 ≤ β i)
    (hRoot : ∀ i q a, boundary (Q i) ‖Q i‖ (namedRoot (T i) r hr (V i) q a) ≤ β i)
    (hAdd : ∀ i q a b, namedRoot (T i) r hr (V i) q (a+b) =
      namedRoot (T i) r hr (V i) q a * namedRoot (T i) r hr (V i) q b)
    (hZero : ∀ i q, namedRoot (T i) r hr (V i) q 0 = 1)
    (hLit : Tendsto (fun i => literalCornerBudget (T i) r hr (V i) (Q i)) ω (𝓝 0))
    (hChain : ∀ p : Chain r hr, Tendsto
      (fun i => chainCornerBudget (T i) r hr (V i) (Q i) p) ω (𝓝 0)) :
    let R := selectedActualSecondRootData ω T r hr dim Q hQ hQQ hne B V (rootPolars T r hr dim Q P)
      ε hε hε0 (fun i q a => hpol i (.root q.val.1 q.val.2 q.property a.val))
      β hβ hβ0 hRoot hAdd hZero hLit hChain
    ∀ i (p : Root r hr) (a : V2 (T i)), R.T i p.val.1 p.val.2 a =
      compressedName T r hr dim Q B P i (.root p.val.1 p.val.2 p.property a.val) := by
  intro R i p a
  exact compressedRoot_at T r hr dim Q B (rootPolars T r hr dim Q P) i p a

variable (R : CornerRoots ω (fun n => rank (B n)) (fun n => V1 (T n)) (fun n => V2 (T n))
  (manuscriptGeometry r hr))
variable (hname : ∀ n (p : Root r hr) (a : V2 (T n)), R.T n p.val.1 p.val.2 a =
  compressedName T r hr dim Q B P n (.root p.val.1 p.val.2 p.property a.val))

include hQ hQQ hne hε hε0 hpol hname in
theorem true_relator_root_killed
    (hAdd : ∀ i (a b : Rel (T i)), V i (relationName (T i) r hr (a+b)) =
      V i (relationName (T i) r hr a) * V i (relationName (T i) r hr b))
    (hL : Tendsto (fun i => literalCornerBudget (T i) r hr (V i) (Q i)) ω (𝓝 0))
    (a : ∀ i, Rel (T i)) :
    (R.root (i0 r hr) (i1 r hr) (cls ω (fun n => V2 (T n)) (fun n => relInclude (T n) (a n)))).toMul = 1 := by
  apply R.root_kill
  have h (i : ℕ) : R.T i (i0 r hr) (i1 r hr) (relInclude (T i) (a i)) =
      compressedName T r hr dim Q B P i (relationName (T i) r hr (a i)) :=
    hname i (relPair r hr) _
  simpa only [h] using compressed_relator_tendsto ω T r hr dim Q hQ hQQ hne B V P ε hε hε0 hpol hAdd hL a

variable (mark : ∀ i, Mark (T i))

def markedName (i : ℕ) : Names (T i) r hr :=
  .root (markerPair r hr).val.1 (markerPair r hr).val.2 (markerPair r hr).property (actualMarkedCoeff T mark i).val

theorem markerWord_value (i : ℕ) :
    value (V i) (markerWord (T i) r hr (mark i)) = V i (markedName T r hr mark i) := by
  simp [markerWord,relWord,letter,value,HaltingConjugacyWords.eval,markedName,markerPair,actualMarkedCoeff,firstInclude,NativeQuadraticAnalytic.firstInclude]

include hQ hQQ hne hε hpol hname in
theorem true_marked_root_survives [NeBot ω]
    (hMark : ∀ᶠ i in ω, 1/8 ≤ markerAt (Q i) (value (V i) (markerWord (T i) r hr (mark i)))) :
    (R.root (i0 r hr) (.inr (.inr ())) (cls ω (fun n => V2 (T n)) (actualMarkedCoeff T mark))).toMul ≠ 1 := by
  have hM := selected_marker_distance ω dim Q hQ hQQ hne B
    (fun i => V i (markedName T r hr mark i)) (fun i => P i (markedName T r hr mark i)) ε hε
    (fun i => hpol i _) (hMark.mono fun i hi => by rw [← markerWord_value T r hr dim V mark i]; exact hi)
  apply R.root_survives _ _ _ (c := 1/4) (by norm_num)
  refine hM.mono fun i hi => ?_
  have hEq : R.T i (i0 r hr) (.inr (.inr ())) (actualMarkedCoeff T mark i) =
      cornerUnitary (B i) (P i (markedName T r hr mark i)) :=
    hname i (markerPair r hr) (actualMarkedCoeff T mark i)
  change 1 / 4 ≤ hsDistance (R.T i (i0 r hr) (.inr (.inr ())) (actualMarkedCoeff T mark i)) 1
  exact hEq.symm ▸ hi

end
end HaltingLCS.QuadraticSelected

#print axioms HaltingLCS.QuadraticSelected.true_relator_root_killed
#print axioms HaltingLCS.QuadraticSelected.true_marked_root_survives

#print axioms HaltingLCS.QuadraticSelected.literal_selected_root_compatible
