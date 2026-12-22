import NativeActualShortPositive

/-! Denominators of all actual two-level draws stay positive. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
namespace HaltingLCS.NativeActualShortDenominators

open HaltingLCS.NativeConcreteKernelSetup
open HaltingLCS.NativeKernelCanonicalTable HaltingLCS.NativeKernelOrderedDraws
open HaltingLCS.NativeActualNestedShape HaltingLCS.NativeActualNestedEnumeration
open HaltingLCS.NativeKernelNestedViews (shortTable flattenView renumber mkWeight)
open HaltingLCS.NativeRootMassArithmetic (Fraction)
open HaltingLCS.NativeLegalViewPackets (CoefficientView)

noncomputable section

private theorem view_weight (x : NativeKernelViews.Input) :
    (NativeKernelViews.view x).2.2.2.2 = x.2.1.2 := by
  unfold NativeKernelViews.view
  split_ifs <;> rfl

attribute [local irreducible] ordinal occurrence in
theorem nth_den_pos {n : ℕ} (S : Selected n) (mat : List NativeCoefficientRows.Row)
    (b : ℕ) (μs : Fin n → Fraction) (hμ : ∀ i, 0 < (μs i).2)
    (i : Fin (layerCount n)) : 0 < (nth S mat b μs i).2.2.2.2.2 := by
  unfold nth NativeKernelEmittedBranchFidelity.emitted
  rw [view_weight]
  change 0 < (occurrence S μs (ordinal S i)).2.2
  unfold occurrence
  rcases ordinal S i with l | z | j
  · apply Nat.mul_pos (by decide)
    exact Nat.zero_lt_of_lt ((NativeKernelDrawSemantics.lineEquiv S true).symm l).isLt
  · positivity
  · exact Nat.mul_pos (hμ j.1) (by positivity)

variable {n : ℕ} (S : Selected n) (mat : List NativeCoefficientRows.Row) (budget : ℕ)
variable (μs : Fin n → Fraction)
local notation "T" => innerIndex S mat budget μs
local notation "o" => outerAt S mat budget μs
variable (S' : ∀ i : Fin (ws S mat budget μs).length, Selected (outerArity S mat budget μs i))

attribute [local irreducible] nth ordinal in
theorem flat_den_pos (hμ : ∀ i, 0 < (μs i).2) (s : Σ i, T i) :
    0 < (flatAt S mat budget μs S' s).2.2.2.2.2 := by
  rcases s with ⟨i,t⟩
  have ho : 0 < (o i).2.2.2.2.2 := by
    unfold outerAt
    exact nth_den_pos S mat budget μs hμ (outerIndex S mat budget μs i)
  have hi : 0 < (innerAt S mat budget μs S' i t).2.2.2.2.2 := by
    unfold innerAt
    exact nth_den_pos (S' i) _ _ _ (fun _ => outer_pos S mat budget μs i) t
  simp only [flatAt, renumber, flattenView, mkWeight]
  exact Nat.mul_pos ho hi

include S' in
theorem short_den_positive (hμ : ∀ i, 0 < (μs i).2) (v : CoefficientView)
    (hv : v ∈ shortTable (n,NativeKernelViews.table ((budget,n,mat),List.ofFn μs))) :
    0 < v.2.2.2.2.2 := by
  rw [shortTable_exact S mat budget μs S'] at hv
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hv
  exact flat_den_pos S mat budget μs S' hμ _

end
end HaltingLCS.NativeActualShortDenominators

#print axioms HaltingLCS.NativeActualShortDenominators.short_den_positive
