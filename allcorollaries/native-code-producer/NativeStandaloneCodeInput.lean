import NativeStandaloneLawSmoothing
import NativeActualRootSelectedProjections

/-! The native root model accepts arbitrary valid, nonempty coordinate
arrays. Zero input weights are permitted: smoothing changes no label and
the original expected error is bounded using the very same model and
completed relator law, at twice the universal constant. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false

namespace HaltingLCS.NativeStandaloneCodeInput

open Matrix
open Papers.LowTotalDegree.BCSHalting CVY CVY.Weighted
open CVYBase (Binary hsSq hsSq_nonneg)
open HaltingLCSCodeNamedPresentation (realExpect)
open NativeRootKernelChecks (Input labels compileInput)
open NativeRootMassArithmetic (Fraction)
open NativeKernelRealDrawLaw (value)
open NativeStandaloneLawSmoothing
open NativeActualRootHonestLinear (label)
open NativeActualRootSelectedModel (model)
open scoped BigOperators

noncomputable section

variable (x : Input)
local notation "X" => smoothInput x
local notation "n" => (labels X).length

theorem length_eq : n = x.2.length := by
  rw [smoothInput_labels]
  simp [labels]

private theorem ofFn_get_cast {α β : Type} (xs : List α) {m : ℕ} (h : m = xs.length)
    (f : α → β) :
    List.ofFn (fun i : Fin m => f (xs.get (i.cast h))) = xs.map f := by
  subst m
  simpa only [Fin.cast_eq_self,List.map_ofFn,Function.comp_def] using congrArg (List.map f) (List.ofFn_get xs)

def originalWeight (i : Fin n) : Fraction :=
  (x.2.get (i.cast (length_eq x))).2

def smoothedWeight (i : Fin n) : Fraction := smoothFraction n (originalWeight x i)

theorem original_sum
    (h : (x.2.map (fun t => value t.2)).sum = 1) :
    ∑ i : Fin n, value (originalWeight x i) = 1 := by
  rw [← List.sum_ofFn]
  exact (congrArg List.sum (ofFn_get_cast x.2 (length_eq x) (fun r => value r.2))).trans h

theorem denominator_at (hden : ∀ r ∈ x.2, 0 < r.2.2) (i : Fin n) :
    0 < (originalWeight x i).2 :=
  hden _ (List.get_mem _ _)

theorem smoothedWeights_exact :
    List.ofFn (smoothedWeight x) = (compileInput X).2 := by
  rw [smoothInput_weights]
  calc
    _ = x.2.map (fun r => smoothFraction n r.2) :=
      ofFn_get_cast x.2 (length_eq x) _
    _ = _ := congrArg (fun k => x.2.map (fun r => smoothFraction k r.2)) (length_eq x)

/-- The chart uses exactly the ambient rank and original coordinate rows. -/
theorem ambient_exact : NativeActualRootHonestLinear.ambientWidth X = x.1 :=
  NativeActualRootHonestLinear.ambientWidth_exact X

theorem label_exact (i : Fin n) :
    label X i =
      NativeBinarySelection.rowVec (NativeActualRootHonestLinear.ambientWidth X)
        (x.2.get (i.cast (length_eq x))).1 := by
  unfold label
  apply congrArg (NativeBinarySelection.rowVec _)
  have hi : i.val < (labels x).length := (smoothInput_labels x) ▸ i.isLt
  have h := congrArg (fun l : List (List Bool) => l[i.val]?) (smoothInput_labels x)
  change (labels X)[i.val]? = (labels x)[i.val]? at h
  rw [List.getElem?_eq_getElem i.isLt,List.getElem?_eq_getElem hi] at h
  calc
    (labels X).get i = (labels x)[i.val]'hi := Option.some.inj h
    _ = (x.2.get (i.cast (length_eq x))).1 := by
      change (x.2.map Prod.fst)[i.val]'hi = (x.2.get (i.cast (length_eq x))).1
      exact List.getElem_map Prod.fst

variable (hn : 0 < x.2.length)
variable (hden : ∀ r ∈ x.2, 0 < r.2.2)
variable (hsum : (x.2.map (fun t => value t.2)).sum = 1)

def originalLaw : PMF (Fin n) := fractionLaw (originalWeight x) (original_sum x hsum)

def smoothedLaw : PMF (Fin n) :=
  fractionLaw (smoothedWeight x)
    (smooth_sum ((length_eq x).symm ▸ hn) (originalWeight x) (original_sum x hsum)
      (denominator_at x hden))

include hn in
theorem smoothed_count_positive : 0 < n := (length_eq x).symm ▸ hn

theorem smoothed_width (hwidth : ∀ r ∈ labels x, r.length = x.1) :
    ∀ r ∈ labels X, r.length = (X).1 := by
  rw [smoothInput_labels]
  exact hwidth

theorem smoothed_mass_exact (j : Fin n) :
    value (smoothedWeight x j) = (smoothedLaw x hn hden hsum j).toReal :=
  (fractionLaw_real (smoothedWeight x) _ j).symm

include hden in
theorem smoothed_num_positive (j : Fin n) : 0 < (smoothedWeight x j).1 :=
  smoothFraction_num_pos (denominator_at x hden j)

include hn hden in
theorem smoothed_den_positive (j : Fin n) : 0 < (smoothedWeight x j).2 :=
  smoothFraction_den_pos (smoothed_count_positive x hn) (denominator_at x hden j)

def selectedModel (hwidth : ∀ r ∈ labels x, r.length = x.1) :
    NativeStableRootCode.Model (label X) (smoothedLaw x hn hden hsum) :=
  model X (smoothedWeight x) (smoothedLaw x hn hden hsum) (smoothedWeights_exact x)
    (smoothed_mass_exact x hn hden hsum) (smoothed_count_positive x hn)
    (smoothed_width x hwidth) (smoothed_num_positive x hden)
    (smoothed_den_positive x hn hden)

variable (hwidth : ∀ r ∈ labels x, r.length = x.1)
local notation "C" => selectedModel x hn hden hsum hwidth

theorem stability_for_original {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    (U : (C).Gen → unitary (Matrix D D ℂ)) :
    ∃ π : Multiplicative (Binary (NativeActualRootHonestLinear.ambientWidth X)) →*
        unitary (Matrix D D ℂ),
      bitRealExpect (originalLaw x hsum) (fun j => hsSq
        ((U ((C).designated j)).val - (π (Multiplicative.ofAdd (label X j))).val)) ≤
      (2 * HaltingLCSCodePresentation.absoluteConstant) *
        realExpect (C).relatorLaw (fun w => hsSq ((CVYFullWordWalk.eval U w).val - 1)) := by
  obtain ⟨π,h⟩ := (C).stable U
  refine ⟨π,?_⟩
  let f := fun j => hsSq
    ((U ((C).designated j)).val - (π (Multiplicative.ofAdd (label X j))).val)
  have hn' : 0 < n := (length_eq x).symm ▸ hn
  have he : bitRealExpect (originalLaw x hsum) f ≤
      2 * bitRealExpect (smoothedLaw x hn hden hsum) f :=
    expect_le_twice hn' (originalWeight x) (original_sum x hsum) (denominator_at x hden) f
      (by intro i; exact hsSq_nonneg _)
  exact he.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h (by norm_num))

end
end HaltingLCS.NativeStandaloneCodeInput

#print axioms HaltingLCS.NativeStandaloneCodeInput.selectedModel
#print axioms HaltingLCS.NativeStandaloneCodeInput.stability_for_original
