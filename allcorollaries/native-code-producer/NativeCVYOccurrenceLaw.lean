import NativeCVYDrawOccurrences
import Mathlib.Algebra.BigOperators.Ring.List

/-! Exact expectation of the occurrence emitter. This reads each
occurrence separately; in particular equal visible question pairs
and repeated pointed masses are never identified by the proof. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 900000

namespace HaltingLCS.NativeCVYOccurrenceLaw

open HaltingLCS.NativeCVYDrawOccurrences
open HaltingLCS.NativeRootMassArithmetic (Fraction)

noncomputable section

def mass (w : Fraction) : ℝ := (w.1 : ℝ) / w.2

theorem mass_mul (a b : Fraction) : mass (mul a b) = mass a * mass b := by
  simp only [mass,mul,Nat.cast_mul]
  exact mul_div_mul_comm _ _ _ _

theorem mass_unit (n : ℕ) : mass (unitMass n) = (1 : ℝ) / n := rfl

def expectation {A : Type} (l : List (A × Fraction)) (f : A → ℝ) : ℝ :=
  (l.map (fun x => mass x.2 * f x.1)).sum

def mean (n : ℕ) (f : ℕ → ℝ) : ℝ :=
  ((1 : ℝ)/n) * ((List.range n).map f).sum

def positiveMean (q : ℕ) (f : ℕ → ℝ) : ℝ := mean (q-1) (fun j => f (j+1))

def hiddenMean (q : ℕ) (f : Option ℕ → ℝ) : ℝ :=
  (f none + positiveMean q (fun u => f (some u))) / 2

def parameterMean (c : Counts) (j : Outer) (f : ℕ → ℝ) : ℝ :=
  if isPointed j then (f 0 + positiveMean (fieldSize c) f) / 2 else mean (fieldSize c) f

def conditionalMean (c : Counts) (j : Outer) (f : Outer × Local → ℝ) : ℝ :=
  (mean (innerLines c) (fun l => mean (fieldSize c) (fun u => f (j,.inl (l,u)))) +
    parameterMean c j (fun t => mean (innerPoints c) (fun z =>
      hiddenMean (fieldSize c) (fun u => f (j,.inr (t,z,u)))))) / 2

def originalMean (p : Input) (f : Outer × Local → ℝ) : ℝ :=
  (mean (outerLines p.1) (fun l => conditionalMean p.1 (.inl l) f) +
    expectation p.2 (fun i => mean (outerPoints p.1)
      (fun v => conditionalMean p.1 (.inr (i,v)) f))) / 2

private theorem exp_append {A : Type} (l r : List (A × Fraction)) (f : A → ℝ) :
    expectation (l++r) f = expectation l f + expectation r f := by
  simp [expectation]

private theorem exp_flatMap {A B : Type} (l : List A) (g : A → List (B × Fraction)) (f : B → ℝ) :
    expectation (l.flatMap g) f = (l.map (fun x => expectation (g x) f)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons, exp_append, ih, List.map_cons, List.sum_cons]

private theorem exp_map_charge {A B : Type} (l : List (A × Fraction))
    (g : A → B) (w : Fraction) (f : B → ℝ) :
    expectation (l.map (fun x => (g x.1,mul w x.2))) f =
      mass w * expectation l (f ∘ g) := by
  simp only [expectation, List.map_map, Function.comp_def, mass_mul, mul_assoc, List.sum_map_mul_left]

private theorem exp_filter_positive {A : Type} (l : List (A × Fraction)) (f : A → ℝ) :
    expectation (l.filter (fun x => 0 < x.2.1)) f = expectation l f := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases h : 0 < x.2.1
    · have hf : (x::l).filter (fun x => 0 < x.2.1) =
          x :: l.filter (fun x => 0 < x.2.1) := by simp [h]
      rw [hf]
      change mass x.2 * f x.1 + expectation (l.filter (fun x => 0 < x.2.1)) f =
        mass x.2 * f x.1 + expectation l f
      rw [ih]
    · have hf : (x::l).filter (fun x => 0 < x.2.1) =
          l.filter (fun x => 0 < x.2.1) := by simp [h]
      rw [hf, ih]
      change expectation l f = mass x.2 * f x.1 + expectation l f
      have hz : mass x.2 = 0 := by
        have hzero : x.2.1 = 0 := by omega
        simp [mass,hzero]
      rw [hz, zero_mul, zero_add]

private theorem hidden_expect (q : ℕ) (f : Option ℕ → ℝ) :
    expectation (NativeCVYDrawOccurrences.hidden q) f = hiddenMean q f := by
  simp only [NativeCVYDrawOccurrences.hidden, nonzeroParameters, expectation, List.map_cons, List.sum_cons,
    List.map_map, Function.comp_def, hiddenMean, positiveMean, mean, mass_unit,
    Nat.cast_ofNat, Nat.cast_mul, List.sum_map_mul_left, div_eq_mul_inv, mul_inv_rev]
  ring

private theorem param_expect (p : Context) (f : ℕ → ℝ) :
    expectation (parameters p) f = parameterMean p.1 p.2.1 f := by
  unfold parameters parameterMean
  split
  · simp only [pointedParameters, nonzeroParameters, expectation, List.map_cons, List.sum_cons,
      List.map_map, Function.comp_def, positiveMean, mean, mass_unit, Nat.cast_ofNat, Nat.cast_mul,
      List.sum_map_mul_left, div_eq_mul_inv, mul_inv_rev]
    ring
  · simp only [allParameters, expectation, List.map_map, Function.comp_def, mean, mass_unit,
      List.sum_map_mul_left]

private theorem ordinaryAt_expect (p : Context × ℕ) (f : Outer × Local → ℝ) :
    expectation (ordinaryAt p) f =
      (mass p.1.2.2 / (2*innerLines p.1.1)) *
        mean (fieldSize p.1.1) (fun u => f (p.1.2.1,.inl (p.2,u))) := by
  simp only [ordinaryAt, expectation, List.map_map, Function.comp_def, mean, mass_mul, mass_unit,
    Nat.cast_mul, Nat.cast_ofNat, mul_assoc, List.sum_map_mul_left, div_eq_mul_inv, mul_inv_rev]
  ring

private theorem ordinary_expect (p : Context) (f : Outer × Local → ℝ) :
    expectation (ordinary p) f = (mass p.2.2 / 2) *
      mean (innerLines p.1) (fun l => mean (fieldSize p.1) (fun u => f (p.2.1,.inl (l,u)))) := by
  rw [ordinary, exp_flatMap]
  simp only [ordinaryAt_expect, mean, Nat.cast_ofNat, Nat.cast_mul, div_eq_mul_inv, mul_inv_rev,
    mul_assoc, List.sum_map_mul_left]
  ring

private theorem options_expect (p : ProbeContext) (f : Outer × Local → ℝ) :
    expectation (options p) f =
      ((mass p.1.1.2.2 * mass p.1.2.2) / (2*innerPoints p.1.1.1)) *
        hiddenMean (fieldSize p.1.1.1) (fun u => f (p.1.1.2.1,.inr (p.1.2.1,p.2,u))) := by
  unfold options
  rw [exp_map_charge (NativeCVYDrawOccurrences.hidden (fieldSize p.1.1.1))
    (fun u => (p.1.1.2.1,.inr (p.1.2.1,p.2,u)))
    (mul (mul p.1.1.2.2 p.1.2.2) (unitMass (2*innerPoints p.1.1.1))) f, hidden_expect]
  simp only [Function.comp_def, mass_mul, mass_unit, Nat.cast_mul, Nat.cast_ofNat]
  ring

private theorem probeAt_expect (p : Context × Parameter) (f : Outer × Local → ℝ) :
    expectation (probeAt p) f = (mass p.1.2.2/2)*mass p.2.2 *
      mean (innerPoints p.1.1) (fun z =>
        hiddenMean (fieldSize p.1.1) (fun u => f (p.1.2.1,.inr (p.2.1,z,u)))) := by
  rw [probeAt, exp_flatMap]
  simp only [options_expect, mean, Nat.cast_mul, Nat.cast_ofNat, div_eq_mul_inv, mul_inv_rev,
    mul_assoc, List.sum_map_mul_left]
  ring

private theorem probe_expect (p : Context) (f : Outer × Local → ℝ) :
    expectation (probe p) f = (mass p.2.2/2) *
      parameterMean p.1 p.2.1 (fun t => mean (innerPoints p.1)
        (fun z => hiddenMean (fieldSize p.1) (fun u => f (p.2.1,.inr (t,z,u))))) := by
  rw [probe, exp_flatMap, ← param_expect]
  simp_rw [probeAt_expect]
  simp only [expectation, mul_assoc, List.sum_map_mul_left]

private theorem atOuter_expect (p : Context) (f : Outer × Local → ℝ) :
    expectation (atOuter p) f = mass p.2.2 * conditionalMean p.1 p.2.1 f := by
  rw [atOuter, exp_append, ordinary_expect, probe_expect]
  unfold conditionalMean
  ring

private theorem outer_expect (p : Input) (f : Outer → ℝ) :
    expectation (outer p) f =
      (mean (outerLines p.1) (fun l => f (.inl l)) +
        expectation p.2 (fun i => mean (outerPoints p.1) (fun v => f (.inr (i,v))))) / 2 := by
  rw [outer,exp_append,exp_flatMap,← exp_filter_positive p.2
    (fun i => mean (outerPoints p.1) (fun v => f (.inr (i,v))))]
  have hOrd : expectation (ordinaryOuter p.1) f =
      mean (outerLines p.1) (fun l => f (.inl l))/2 := by
    simp only [ordinaryOuter, expectation, List.map_map, Function.comp_def, mean, mass_unit,
      Nat.cast_mul, Nat.cast_ofNat, div_eq_mul_inv, mul_inv_rev, List.sum_map_mul_left]
    ring
  have hPoint (i : PointMass) : expectation (pointedAt (p.1,i)) f =
      mass i.2 * mean (outerPoints p.1) (fun v => f (.inr (i.1,v))) / 2 := by
    simp only [pointedAt, expectation, List.map_map, Function.comp_def, mean, mass_mul,
      mass_unit, Nat.cast_mul, Nat.cast_ofNat, div_eq_mul_inv, mul_inv_rev, mul_assoc,
      List.sum_map_mul_left]
    ring
  rw [hOrd]
  simp_rw [hPoint]
  simp only [expectation, div_eq_mul_inv, List.sum_map_mul_right]
  ring

/-- Exactly the native CVY weighted average over all ordered draws,
with independent choices conditional on the visible outer label.
No packet or question deduplication is used by this theorem. -/
theorem draws_expect_exact (p : Input) (f : Outer × Local → ℝ) :
    expectation (draws p) f = originalMean p f := by
  rw [draws, exp_flatMap]
  simp only [atOuter_expect]
  change expectation (outer p) (fun j => conditionalMean p.1 j f) = _
  exact outer_expect p _

end

end HaltingLCS.NativeCVYOccurrenceLaw

#print axioms HaltingLCS.NativeCVYOccurrenceLaw.draws_expect_exact
