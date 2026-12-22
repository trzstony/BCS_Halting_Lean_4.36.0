import NativeMIPAdaptiveSyntax
import NativeAdaptivePhysicalPath

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace HaltingLCS.NativeAdaptiveTranscript

open Matrix NativeSequentialUnitaryDensity
open scoped BigOperators

private theorem mapped_flatMap_sum {A B C : Type*} [AddMonoid C]
    (l : List A) (g : A → List B) (f : B → C) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons,List.map_append,List.sum_append,ih]

private theorem tuples_two (m : ℕ) :
    tuples m 2 = (List.range m).flatMap fun a => (List.range m).map fun b => [a,b] := by
  have h : tuples m 1 = (List.range m).map fun b => [b] := by
    simp only [tuples,List.map_cons,List.map_nil]
    rw [← List.map_eq_flatMap]
  change (List.range m).flatMap (fun a => (tuples m 1).map (a :: ·)) = _
  rw [h]
  simp only [List.map_map]
  rfl

private theorem map_sum_if {A B : Type*} (l : List A) (pred : A → Bool)
    (g : A → B) (f : B → ℝ) :
    ((l.flatMap fun a => if pred a then [g a] else []).map f).sum =
      (l.map fun a => if pred a then f (g a) else 0).sum := by
  rw [mapped_flatMap_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  cases pred a <;> simp

private theorem range_map_sum (m : ℕ) (f : ℕ → ℝ) :
    ((List.range m).map f).sum = ∑ i : Fin m, f i.val := by
  have h : List.range m = List.ofFn (fun i : Fin m => i.val) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  rw [h,List.map_ofFn,List.sum_ofFn]
  rfl

/-- Exact finite accepted-path sum for simultaneous questions implemented by
two sequential messages, with no answer leaked to the second party. -/
theorem oneRound_path_sum (V : OneRound) (w : Input) (f : List Event → ℝ) :
    (((ofOneRound V).acceptedPaths w).map f).sum =
      ∑ s : Fin (2 ^ V.seedBits w), ∑ a : Fin (2 ^ V.answerBits w),
        ∑ b : Fin (2 ^ V.answerBits w),
        if V.accept ((w,s.val),(a.val,b.val)) then
          f [(Encodable.encode (1, ([] : History), V.bob (w,s.val)),1,b.val),
             (Encodable.encode (0, ([] : History), V.alice (w,s.val)),0,a.val)] else 0 := by
  unfold Verifier.acceptedPaths
  rw [← List.flatMap_def,mapped_flatMap_sum]
  have hseed : (ofOneRound V).seedCount w = 2 ^ V.seedBits w := rfl
  rw [hseed]
  -- Replace all finite range maps by Fin sums without discarding duplicates.
  rw [range_map_sum]
  apply Finset.sum_congr rfl
  intro s _
  unfold Verifier.acceptedForSeed
  rw [map_sum_if]
  change ((tuples (2 ^ V.answerBits w) 2).map _).sum = _
  rw [tuples_two,mapped_flatMap_sum]
  rw [range_map_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [List.map_map]
  rw [range_map_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [Function.comp_apply,ofOneRound_accept,ofOneRound_path]

end HaltingLCS.NativeAdaptiveTranscript
#print axioms HaltingLCS.NativeAdaptiveTranscript.oneRound_path_sum
