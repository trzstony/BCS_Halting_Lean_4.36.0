import NativeQuadraticAnalyticSelectedSpec
import NativeQuadraticAnalyticSelectedActualFirstStage
import NativeQuadraticAnalyticSelectedActualTableTransfer

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 3500
open scoped Topology BigOperators Matrix.Norms.Frobenius

namespace HaltingLCS.QuadraticSelected
open HaltingLCS.LiteralTests
open Filter Matrix Papers.LowTotalDegree.BCSHalting
open HaltingLCSExtendSplits HaltingLCSExtendTraceGerm HaltingLCSExtendGerm HaltingLCSExtendUniform
open HaltingLCS.DetectingSupport
open SlofstraSixRows BaseRestrictionGap

noncomputable section
variable (Ω : Ultrafilter ℕ)
variable (T : ℕ → Spec) (r : ℕ) (hr : 4 < r)
variable (mark : ∀ n, Mark (T n)) (dim : ℕ → ℕ)
variable (U₀ : ∀ n, JN (T n) r hr (mark n) → U (Fin (dim n)))
variable (π : ∀ n, PairRepr (D := Fin (dim n)) (T n) r hr) (hd : ∀ n, 0 < dim n)
variable (hMean : Tendsto (fun n => rootMean (T n) r hr (mark n) (U₀ n) (π n)) (Ω : Filter ℕ) (𝓝 0))

abbrev initialApprox := actualApproxRoots (Ω : Filter ℕ) T r hr mark dim U₀ π hd hMean

theorem actual_rel_germs_killed (a : ∀ n, Rel (T n)) :
    let A := initialApprox Ω T r hr mark dim U₀ π hd hMean
    (A.root (i0 r hr) (i1 r hr)
      (cls (Ω : Filter ℕ) (fun n => V2 (T n)) (fun n => relInclude (T n) (a n)))).toMul = 1 := by
  let A := initialApprox Ω T r hr mark dim U₀ π hd hMean
  change (A.root _ _ (cls _ _ _)).toMul = _
  apply A.root_kill
  apply tendsto_of_sq_bound (fun _ => TracialUnitaryQuotient.distance_nonneg _ _)
    (b := fun n => 20 * rootMean (T n) r hr (mark n) (U₀ n) (π n))
  · intro n
    let : Nonempty (Fin (dim n)) := ⟨⟨0,hd n⟩⟩
    change hsDistance ((indexedAddRoot T r hr dim π n (i0 r hr) (i1 r hr)
      (relInclude (T n) (a n))).toMul) 1 ^ 2 ≤ _
    have he : (indexedAddRoot T r hr dim π n (i0 r hr) (i1 r hr)
        (relInclude (T n) (a n))).toMul = rootValue (T n) r hr (π n) (relPair r hr)
        (relInclude (T n) (a n)) :=
      indexedAddRoot_eq T r hr dim π n (relPair r hr) _
    rw [he]
    exact full_rel_sq (T n) r hr (mark n) (U₀ n) (π n) (a n)
  · simpa only [mul_zero] using hMean.const_mul 20

def actualMarkedCoeff (n : ℕ) : V2 (T n) :=
  firstInclude (T n) (literalMarker (mark n))

include hd hMean in
theorem initial_marker_nonidentity
    (hmark : ∀ᶠ n in (Ω : Filter ℕ),
      1/4 ≤ hsDistance (replacedMarker (T n) r hr (mark n) (π n)) 1) :
    let A := initialApprox Ω T r hr mark dim U₀ π hd hMean
    (A.root (i0 r hr) (.inr (.inr ()))
      (cls (Ω : Filter ℕ) (fun n => V2 (T n)) (actualMarkedCoeff T mark))).toMul ≠ 1 := by
  let A := initialApprox Ω T r hr mark dim U₀ π hd hMean
  change (A.root _ _ (cls _ _ _)).toMul ≠ _
  apply A.root_survives _ _ _ (c := 1/4) (by norm_num)
  filter_upwards [hmark] with n hn
  change 1/4 ≤ hsDistance ((indexedAddRoot T r hr dim π n (i0 r hr) (.inr (.inr ()))
    (actualMarkedCoeff T mark n)).toMul) 1
  have hEq : (indexedAddRoot T r hr dim π n (i0 r hr) (.inr (.inr ()))
      (actualMarkedCoeff T mark n)).toMul =
      replacedMarker (T n) r hr (mark n) (π n) :=
    indexedAddRoot_eq T r hr dim π n (markerPair r hr) _
  rwa [hEq]

end
end HaltingLCS.QuadraticSelected

#print axioms HaltingLCS.QuadraticSelected.actual_rel_germs_killed
#print axioms HaltingLCS.QuadraticSelected.initial_marker_nonidentity
