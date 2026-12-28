import NativeQuadraticAnalyticSelectedActualApproxRoots
import NativeQuadraticAnalyticSelectedSpec

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4000
open scoped Topology BigOperators Matrix.Norms.Frobenius

namespace HaltingLCS.QuadraticSelected
open HaltingLCS.LiteralTests
open Filter Matrix Papers.LowTotalDegree.BCSHalting
open HaltingLCSExtendTable HaltingLCSExtendTraceGerm HaltingLCSExtendGerm
open HaltingLCSExtendSplits HaltingLCSExtendInput HaltingLCSRootWords
open BaseRestrictionGap SlofstraSixRows HaltingLCSExtendUniform

noncomputable section
variable {ι : Type} (ω : Filter ι)
variable (T : ι → Spec) (r : ℕ) (hr : 4 < r)
variable (mark : ∀ n, Mark (T n)) (dim : ι → ℕ)
variable (U₀ : ∀ n, JN (T n) r hr (mark n) → U (Fin (dim n)))
variable (π : ∀ n, PairRepr (D := Fin (dim n)) (T n) r hr)
variable (hd : ∀ n, 0 < dim n)
variable (hMean : Tendsto (fun n => rootMean (T n) r hr (mark n) (U₀ n) (π n)) ω (𝓝 0))

abbrev rootApprox := actualApproxRoots ω T r hr mark dim U₀ π hd hMean

def actualTable :
    ApproxIndexTable (rootApprox ω T r hr mark dim U₀ π hd hMean) (Table r) (Permutations r) := by
  let A := rootApprox ω T r hr mark dim U₀ π hd hMean
  let εt := fun n => tableBudget (T n) r hr (mark n) (U₀ n) (π n)
  let εp := fun n => 4 * permBudget (T n) r hr (mark n) (U₀ n) (π n)
  have ht : Tendsto εt ω (𝓝 0) := by
    simpa only [εt, tableBudget, mul_zero] using hMean.const_mul
      (5 * Fintype.card (TablePattern r) : ℝ)
  have hp : Tendsto εp ω (𝓝 0) := by
    simpa only [εp, permBudget, mul_zero] using
      (hMean.const_mul (5 * Fintype.card (Permutations r × Root r hr) : ℝ)).const_mul 4
  refine tableOfUniformSq A (fun g n => binaryVal (T n) r hr (mark n) (U₀ n) g)
    εt εp ht hp ?_ ?_
  · intro n g h
    rw [← table_defect_side]
    exact table_pattern_sq (T n) r hr (mark n) (U₀ n) (π n) (.inl (g,h))
  · intro n σ i j a hij
    let : Nonempty (Fin (dim n)) := ⟨⟨0,hd n⟩⟩
    let q : Root r hr := ⟨(i,j),hij⟩
    change hsDistance
      (binaryVal (T n) r hr (mark n) (U₀ n) (permTable r σ) *
        (indexedAddRoot T r hr dim π n i j (firstInclude (T n) a)).toMul *
        (binaryVal (T n) r hr (mark n) (U₀ n) (permTable r σ))⁻¹)
      (indexedAddRoot T r hr dim π n (indexPerm r σ i) (indexPerm r σ j)
        (firstInclude (T n) a)).toMul ^ 2 ≤ εp n
    have hh (v : V2 (T n)) : (indexedAddRoot T r hr dim π n (indexPerm r σ i)
        (indexPerm r σ j) v).toMul = rootValue (T n) r hr (π n) (relabelRoot r hr σ q) v :=
      indexedAddRoot_eq T r hr dim π n (relabelRoot r hr σ q) v
    rw [indexedAddRoot_eq T r hr dim π n q, hh]
    exact perm_uniform_sq (T n) r hr (mark n) (U₀ n) (π n) σ q a

include hd hMean in
theorem actual_table_overlap (p : TopPair r) :
    Tendsto (fun n => hsDistance
      ((actualTable ω T r hr mark dim U₀ π hd hMean).U
        (Matrix.SpecialLinearGroup.transvection p.property 1) n)
      (((rootApprox ω T r hr mark dim U₀ π hd hMean).T n (.inl p.val.1) (.inl p.val.2)
        ((rootApprox ω T r hr mark dim U₀ π hd hMean).includeD n
          ((rootApprox ω T r hr mark dim U₀ π hd hMean).unit n))).toMul)) ω (𝓝 0) := by
  apply tendsto_of_sq_bound (fun _ => TracialUnitaryQuotient.distance_nonneg _ _)
    (b := fun n => tableBudget (T n) r hr (mark n) (U₀ n) (π n))
  · intro n
    change hsDistance (binaryVal (T n) r hr (mark n) (U₀ n)
      (Matrix.SpecialLinearGroup.transvection p.property 1))
      ((indexedAddRoot T r hr dim π n (.inl p.val.1) (.inl p.val.2)
        (firstInclude (T n) (firstUnit (T n)))).toMul) ^ 2 ≤ _
    rw [indexedAddRoot_eq T r hr dim π n ⟨(.inl p.val.1,.inl p.val.2),topAllowed p.property⟩]
    rw [← top_identification_defect]
    exact table_pattern_sq (T n) r hr (mark n) (U₀ n) (π n) (.inr p)
  · simpa only [tableBudget, mul_zero] using hMean.const_mul
      (5 * Fintype.card (TablePattern r) : ℝ)

end
end HaltingLCS.QuadraticSelected

#print axioms HaltingLCS.QuadraticSelected.actualTable
#print axioms HaltingLCS.QuadraticSelected.actual_table_overlap
