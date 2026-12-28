import NativeQuadraticAnalyticSelectedSpec
import CornerDetectingLimit

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 3500
open scoped Topology BigOperators Matrix.Norms.Frobenius

namespace HaltingLCS.QuadraticSelected
open HaltingLCS.LiteralTests
open Filter Matrix Papers.LowTotalDegree.BCSHalting
open HaltingLCSExtendSplits HaltingLCSExtendTraceGerm HaltingLCSExtendUniform
open HaltingLCSExtendWords.Base HaltingLCS.DetectingSupport
open BaseRestrictionGap SlofstraSixRows

noncomputable section
variable {ι : Type} (ω : Filter ι)
variable (T : ι → Spec) (r : ℕ) (hr : 4 < r)
variable (mark : ∀ n, Mark (T n)) (dim : ι → ℕ)
variable (U₀ : ∀ n, JN (T n) r hr (mark n) → U (Fin (dim n)))
variable (π : ∀ n, PairRepr (D := Fin (dim n)) (T n) r hr)

def indexedAddRoot (n : ι) (i j : Index r) : V2 (T n) →+ Additive (U (Fin (dim n))) := by
  classical
  exact if h : (manuscriptGeometry r hr).Allowed i j then
    { toFun := fun a => Additive.ofMul (rootValue (T n) r hr (π n) ⟨(i,j),h⟩ a)
      map_zero' := Additive.toMul.injective (rootValue_zero (T n) r hr (π n) ⟨(i,j),h⟩)
      map_add' := fun a b => Additive.toMul.injective (rootValue_add (T n) r hr (π n) ⟨(i,j),h⟩ a b) }
    else 0

theorem indexedAddRoot_eq (n : ι) (q : Root r hr) (a : V2 (T n)) :
    (indexedAddRoot T r hr dim π n q.val.1 q.val.2 a).toMul =
      rootValue (T n) r hr (π n) q a := by
  simp [indexedAddRoot, q.property]

variable (hd : ∀ n, 0 < dim n)

include hd in
/-- The actual rounded input and actual detecting laws produce the
full-space approximation object needed by the first tracial extension. -/
def actualApproxRoots
    (hMean : Tendsto (fun n => rootMean (T n) r hr (mark n) (U₀ n) (π n)) ω (𝓝 0)) :
    ApproxRoots ω dim (fun n => V1 (T n)) (fun n => V2 (T n)) (manuscriptGeometry r hr) := by
  let εc := fun n => commBudget (T n) r hr (mark n) (U₀ n) (π n)
  let εm := fun n => multBudget (T n) r hr (mark n) (U₀ n) (π n)
  have hC : Tendsto εc ω (𝓝 0) := by
    simpa only [εc, commBudget, mul_zero] using hMean.const_mul
      (5 * Fintype.card (Compat r hr) : ℝ)
  have hM : Tendsto εm ω (𝓝 0) := by
    simpa only [εm, multBudget, mul_zero] using hMean.const_mul
      (5 * Fintype.card (Chain r hr) : ℝ)
  have heM := multiplication_budget_tendsto (fun (_ : ι) => 0) εc εm tendsto_const_nhds hC hM
  simp only [mul_zero, add_zero] at heM
  refine ofUniformSq (fun n => V1 (T n)) (fun n => V2 (T n)) (manuscriptGeometry r hr)
    (indexedAddRoot T r hr dim π) (fun n => firstInclude (T n)) (fun _ => coefficientProduct 2 2)
    (fun n => firstUnit (T n)) (fun n => firstUnit_product_left (T n))
    (fun n => firstUnit_product_right (T n)) _ _
    (by simpa only [mul_zero] using hC.const_mul 256) heM ?_ ?_
  · intro n i j k l a b hij hkl hcompat
    let : Nonempty (Fin (dim n)) := ⟨⟨0,hd n⟩⟩
    let q : Compat r hr := ⟨(⟨(i,j),hij⟩,⟨(k,l),hkl⟩), hcompat.2,hcompat.1⟩
    rw [indexedAddRoot_eq T r hr dim π n q.val.1, indexedAddRoot_eq T r hr dim π n q.val.2]
    exact full_comm_sq (T n) r hr (mark n) (U₀ n) (π n) q a b
  · intro n i j k a b hij hjk hik
    let : Nonempty (Fin (dim n)) := ⟨⟨0,hd n⟩⟩
    let q : Chain r hr := ⟨(i,j,k),hij,hjk,⟨hik, hij.2.trans hjk.2⟩⟩
    have hL (v : V2 (T n)) : (indexedAddRoot T r hr dim π n i j v).toMul =
        rootValue (T n) r hr (π n) (chainLeft r hr q) v :=
      indexedAddRoot_eq T r hr dim π n (chainLeft r hr q) v
    have hR (v : V2 (T n)) : (indexedAddRoot T r hr dim π n j k v).toMul =
        rootValue (T n) r hr (π n) (chainRight r hr q) v :=
      indexedAddRoot_eq T r hr dim π n (chainRight r hr q) v
    have hO (v : V2 (T n)) : (indexedAddRoot T r hr dim π n i k v).toMul =
        rootValue (T n) r hr (π n) (chainOut r hr q) v :=
      indexedAddRoot_eq T r hr dim π n (chainOut r hr q) v
    rw [hL, hR, hO]
    exact full_mul_sq (T n) r hr (mark n) (U₀ n) (π n) q a b

end
end HaltingLCS.QuadraticSelected

#print axioms HaltingLCS.QuadraticSelected.actualApproxRoots
