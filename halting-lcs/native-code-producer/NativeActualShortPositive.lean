import NativeActualNestedEnumeration
import NativeCatalogueEnumeration
import NativeShortHonestCatalogue

/-! Positive short occurrences and unique visible short questions.
Occurrences are kept distinct even when their ordered slots coincide. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 550000
namespace HaltingLCS.NativeActualShortPositive

open HaltingLCS.NativeConcreteKernelSetup
open HaltingLCS.NativeKernelCanonicalTable HaltingLCS.NativeKernelOrderedDraws
open HaltingLCS.NativeActualNestedShape HaltingLCS.NativeActualNestedEnumeration
open HaltingLCS.NativeKernelNestedViews (shortTable flattenView renumber mkWeight)
open HaltingLCS.NativeRootMassArithmetic (Fraction)
open HaltingLCS.NativeLegalViewPackets (CoefficientView)
open HaltingLCS.NativeHonestDualCatalogue (questionKey)

noncomputable section

private theorem view_weight (x : NativeKernelViews.Input) :
    (NativeKernelViews.view x).2.2.2.2 = x.2.1.2 := by
  unfold NativeKernelViews.view
  split_ifs <;> rfl

attribute [local irreducible] ordinal occurrence in
theorem nth_num_pos {n : ℕ} (S : Selected n) (mat : List NativeCoefficientRows.Row)
    (budget : ℕ) (μs : Fin n → Fraction) (hμ : ∀ i, 0 < (μs i).1)
    (i : Fin (layerCount n)) : 0 < (nth S mat budget μs i).2.2.2.2.1 := by
  unfold nth NativeKernelEmittedBranchFidelity.emitted
  rw [view_weight]
  change 0 < (occurrence S μs (ordinal S i)).2.1
  unfold occurrence
  rcases ordinal S i with q | q | q
  · exact Nat.zero_lt_one
  · exact Nat.zero_lt_one
  · exact hμ q.1

variable {n : ℕ} (S : Selected n) (mat : List NativeCoefficientRows.Row) (budget : ℕ)
variable (μs : Fin n → Fraction)
local notation "I" => Fin (ws S mat budget μs).length
local notation "T" => innerIndex S mat budget μs
local notation "o" => outerAt S mat budget μs
local notation "D" => ((n,NativeKernelViews.table ((budget,n,mat),List.ofFn μs)))
variable (S' : ∀ i : Fin (ws S mat budget μs).length, Selected (outerArity S mat budget μs i))

attribute [local irreducible] nth ordinal in
theorem flat_num_pos (hμ : ∀ i, 0 < (μs i).1) (s : Σ i, T i) :
    0 < (flatAt S mat budget μs S' s).2.2.2.2.1 := by
  rcases s with ⟨i,t⟩
  have hout : 0 < (o i).2.2.2.2.1 := by
    unfold outerAt
    exact nth_num_pos S mat budget μs hμ (outerIndex S mat budget μs i)
  have hin : 0 < (innerAt S mat budget μs S' i t).2.2.2.2.1 := by
    unfold innerAt
    exact nth_num_pos (S' i) _ _ _ (fun _ => Nat.zero_lt_one) t
  simp only [flatAt, renumber, flattenView, mkWeight]
  exact Nat.mul_pos hout hin

include S' in
theorem short_all_positive (hμ : ∀ i, 0 < (μs i).1) (v : CoefficientView)
    (hv : v ∈ shortTable D) : 0 < v.2.2.2.2.1 := by
  rw [shortTable_exact S mat budget μs S'] at hv
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hv
  exact flat_num_pos S mat budget μs S' hμ _

private theorem keys_ofFn {d : ℕ} (y : Fin d → CoefficientView)
    (hY : Function.Injective (fun i => (y i).2.1))
    (rows : List NativeCoefficientRows.Row) :
    ((NativeShortHonestCatalogue.questions (List.ofFn y,rows)).map questionKey).Nodup := by
  unfold NativeShortHonestCatalogue.questions
  simp only [List.map_ofFn]
  apply List.nodup_ofFn.mpr
  intro i j h
  have h' := congrArg Prod.snd h
  change 2 * (y i).2.1 + 1 = 2 * (y j).2.1 + 1 at h'
  apply hY
  change (y i).2.1 = (y j).2.1
  omega

include S' in
theorem short_keys_nodup (rows : List NativeCoefficientRows.Row) :
    ((NativeShortHonestCatalogue.questions (shortTable D,rows)).map questionKey).Nodup := by
  rw [shortTable_exact S mat budget μs S']
  apply keys_ofFn
  intro i j h
  let e := (finSigmaFinEquiv (n := lengthAt S mat budget μs)).symm
  have h' : viewKey S mat budget μs (e i) = viewKey S mat budget μs (e j) :=
    (key_at S mat budget μs S' (e i)).trans (h.trans (key_at S mat budget μs S' (e j)).symm)
  exact e.injective ((viewKey S mat budget μs).injective h')

end
end HaltingLCS.NativeActualShortPositive

#print axioms HaltingLCS.NativeActualShortPositive.short_all_positive
#print axioms HaltingLCS.NativeActualShortPositive.short_keys_nodup
