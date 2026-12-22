import NativeCVYOccurrenceLaw
import NativeCVYDrawTransport
import Papers.LowTotalDegree.BCSHalting.CVYBitConditionalLaw

/-! Identify the exact rational occurrence table with the full typed CVY
draw law. The only incoming weights are those on the original pointed
indices; all branch and private-parameter weights are derived here. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace HaltingLCS.NativeCVYIndexedLaw

open Papers.LowTotalDegree.BCSHalting
open CVY
open HaltingLCS.NativeCVYDrawOccurrences
open HaltingLCS.NativeCVYOccurrenceLaw
open HaltingLCS.NativeCVYInnerLineTransport
open HaltingLCS.NativeCVYDrawTransport
open scoped BigOperators

noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n m s : ℕ}

structure Codes (F : Type) [Field F] [Fintype F] [DecidableEq F] (m s : ℕ) (c : Counts) where
  outerLine : Fin (outerLines c) ≃ LocalVerifierSampler.Line F m
  outerPoint : Fin (outerPoints c) ≃ Point F m
  innerLine : Fin (innerLines c) ≃ LocalVerifierSampler.Line F s
  innerPoint : Fin (innerPoints c) ≃ Point F s
  scalar : Fin (fieldSize c) ≃ F
  nonzero : Fin (fieldSize c-1) ≃ NonzeroParameter F
  zero_code : (scalar.symm 0).val = 0
  nonzero_code : ∀ t, (scalar.symm t.val).val = (nonzero.symm t).val + 1

variable {c : Counts} (E : Codes F m s c)

def outerCode : OuterQuestion F n m → Outer
  | .inl l => .inl (E.outerLine.symm l).val
  | .inr (i,v) => .inr (i.val,(E.outerPoint.symm v).val)

def drawCode : BitDraw F n m s → Outer × Local
  | .inl (j,l,u) => (outerCode E j,.inl ((E.innerLine.symm l).val,(E.scalar.symm u).val))
  | .inr ((j,t,z),u) => (outerCode E j,.inr ((E.scalar.symm t).val,(E.innerPoint.symm z).val,
      u.map (fun v => (E.scalar.symm v.val).val)))

private theorem list_sum_range (r : ℕ) (f : ℕ → ℝ) :
    ((List.range r).map f).sum = ∑ j ∈ Finset.range r, f j := by
  induction r with
  | zero => simp
  | succ r ih => rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih,
      List.map_singleton, List.sum_singleton]

theorem uniform_mean {A : Type} [Fintype A] [Nonempty A] {r : ℕ}
    (e : Fin r ≃ A) (f : ℕ → ℝ) :
    bitRealExpect (bitUniform A) (fun a => f (e.symm a).val) = mean r f := by
  rw [bitRealExpect_uniform]
  calc
    _ = 𝔼 i : Fin r, f i.val := Fintype.expect_equiv e.symm _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, Fin.sum_univ_eq_sum_range]
      unfold mean
      rw [list_sum_range]
      ring

theorem parameter_mean (j : OuterQuestion F n m) (f : ℕ → ℝ) :
    bitRealExpect (probeParameterLaw j) (fun t => f (E.scalar.symm t).val) =
      parameterMean c (outerCode E j) f := by
  rcases j with l | ⟨i,v⟩
  · exact uniform_mean E.scalar f
  · unfold probeParameterLaw
    rw [bitRealExpect_fair]
    simp only [ite_true, Bool.false_eq_true, ite_false, bitRealExpect_pure, E.zero_code,
      bitRealExpect_map]
    simp only [Function.comp_def, E.nonzero_code]
    change (f 0 + bitRealExpect (bitUniform (NonzeroParameter F)) (fun u =>
      f ((E.nonzero.symm u).val + 1))) / 2 = _
    rw [uniform_mean E.nonzero (fun i => f (i+1))]
    rfl

theorem option_mean (f : Option ℕ → ℝ) :
    bitRealExpect (optionLaw F) (fun t => f (t.map (fun u => (E.scalar.symm u.val).val))) =
      hiddenMean (fieldSize c) f := by
  rw [optionLaw, bitRealExpect_fair]
  simp only [ite_true, Bool.false_eq_true, ite_false, bitRealExpect_pure, bitRealExpect_map,
    Option.map_none]
  simp only [Function.comp_def, Option.map_some, E.nonzero_code]
  rw [uniform_mean E.nonzero (fun u => f (some (u+1)))]
  unfold hiddenMean positiveMean
  ring

def perOuterDraw (j : OuterQuestion F n m) (hs : 0 < s) : PMF (BitDraw F n m s) :=
  (bitUniform Bool).bind fun localTest =>
    if localTest then (ordinaryPairLaw hs).map fun r => Sum.inl (j,r.1,r.2)
    else (probeBranch j).map fun r => Sum.inr ((j,r.1,r.2.1),r.2.2)

theorem ordinary_clause_mean (hs : 0 < s) (j : OuterQuestion F n m) (f : Outer × Local → ℝ) :
    bitRealExpect ((ordinaryPairLaw hs).map (fun r : LocalVerifierSampler.Line F s × F =>
      (Sum.inl (j,r.1,r.2) : BitDraw F n m s))) (f ∘ drawCode E) =
      mean (innerLines c) (fun l => mean (fieldSize c)
        (fun u => f (outerCode E j,.inl (l,u)))) := by
  let _ := LocalVerifierSampler.line_nonempty (F := F) hs
  simp only [ordinaryPairLaw, bitRealExpect_map, bitRealExpect_bind]
  simp only [Function.comp_def, drawCode]
  have hU (l : LocalVerifierSampler.Line F s) :
      bitRealExpect (bitUniform F) (fun u => f (outerCode E j,
        (.inl ((E.innerLine.symm l).val,(E.scalar.symm u).val) : Local))) =
      mean (fieldSize c) (fun u => f (outerCode E j,.inl ((E.innerLine.symm l).val,u))) :=
    uniform_mean E.scalar (fun u => f (outerCode E j,.inl ((E.innerLine.symm l).val,u)))
  simp_rw [hU]
  exact uniform_mean E.innerLine (fun l => mean (fieldSize c)
    (fun u => f (outerCode E j,.inl (l,u))))

theorem probe_clause_mean (j : OuterQuestion F n m) (f : Outer × Local → ℝ) :
    bitRealExpect ((probeBranch j).map (fun r : F × Point F s × Option (NonzeroParameter F) =>
      (Sum.inr ((j,r.1,r.2.1),r.2.2) : BitDraw F n m s))) (f ∘ drawCode E) =
      parameterMean c (outerCode E j) (fun t => mean (innerPoints c)
        (fun z => hiddenMean (fieldSize c) (fun u => f (outerCode E j,.inr (t,z,u))))) := by
  simp only [probeBranch, bitRealExpect_map, bitRealExpect_bind]
  simp only [Function.comp_def, drawCode]
  have hO (t : F) (z : Point F s) :
      bitRealExpect (optionLaw F) (fun u => f (outerCode E j,
        (.inr ((E.scalar.symm t).val,(E.innerPoint.symm z).val,
          u.map (fun v => (E.scalar.symm v.val).val)) : Local))) =
      hiddenMean (fieldSize c) (fun u => f (outerCode E j,.inr ((E.scalar.symm t).val,(E.innerPoint.symm z).val,u))) :=
    option_mean E (fun u => f (outerCode E j,.inr ((E.scalar.symm t).val,(E.innerPoint.symm z).val,u)))
  simp_rw [hO]
  have hP (t : F) :
      bitRealExpect (bitUniform (Point F s)) (fun z =>
        hiddenMean (fieldSize c) (fun u => f (outerCode E j,.inr ((E.scalar.symm t).val,(E.innerPoint.symm z).val,u)))) =
      mean (innerPoints c) (fun z =>
        hiddenMean (fieldSize c) (fun u => f (outerCode E j,.inr ((E.scalar.symm t).val,z,u)))) :=
    uniform_mean E.innerPoint (fun z =>
      hiddenMean (fieldSize c) (fun u => f (outerCode E j,.inr ((E.scalar.symm t).val,z,u))))
  simp_rw [hP]
  exact parameter_mean E j (fun t => mean (innerPoints c)
    (fun z => hiddenMean (fieldSize c) (fun u => f (outerCode E j,.inr (t,z,u)))))

theorem conditional_mean (hs : 0 < s) (j : OuterQuestion F n m) (f : Outer × Local → ℝ) :
    bitRealExpect (perOuterDraw j hs) (f ∘ drawCode E) = conditionalMean c (outerCode E j) f := by
  rw [perOuterDraw, bitRealExpect_fair]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  rw [ordinary_clause_mean E, probe_clause_mean E]
  rfl

/-- The law obtained by using the given weighted input occurrences to
choose the pointed index; the ordinary half remains uniform on lines. -/
def weightedOuter (μ : PMF (Fin n)) (hm : 0 < m) : PMF (OuterQuestion F n m) :=
  letI := LocalVerifierSampler.line_nonempty (F := F) hm
  (bitUniform Bool).bind fun branch =>
    if branch then (bitUniform (LocalVerifierSampler.Line F m)).map Sum.inl
    else μ.bind fun i => (bitUniform (Point F m)).map fun v => Sum.inr (i,v)

theorem outerMean_exact (p : List PointMass) (μ : PMF (Fin n)) (hm : 0 < m)
    (hμ : ∀ f : ℕ → ℝ, expectation p f = bitRealExpect μ (fun i => f i.val))
    (f : Outer → ℝ) :
    bitRealExpect (weightedOuter (F := F) μ hm) (f ∘ outerCode E) =
      (mean (outerLines c) (fun l => f (.inl l)) +
        expectation p (fun i => mean (outerPoints c) (fun v => f (.inr (i,v))))) / 2 := by
  let _ := LocalVerifierSampler.line_nonempty (F := F) hm
  rw [weightedOuter, bitRealExpect_fair]
  simp only [ite_true, Bool.false_eq_true, ite_false, bitRealExpect_map, bitRealExpect_bind]
  simp only [Function.comp_def, outerCode]
  rw [uniform_mean E.outerLine (fun l => f (.inl l))]
  have hv (i : Fin n) : bitRealExpect (bitUniform (Point F m)) (fun v =>
      f (.inr (i.val,(E.outerPoint.symm v).val))) =
      mean (outerPoints c) (fun v => f (.inr (i.val,v))) := uniform_mean E.outerPoint (fun v => f (.inr (i.val,v)))
  simp_rw [hv]
  rw [hμ]

/-- Full equality with the weighted actual CVY draw law, retaining each
occurrence separately on the native side. Only the incoming pointed
input measure is supplied by the enclosing kernel construction. -/
theorem draws_fullLaw (p : List PointMass) (μ : PMF (Fin n)) (hm : 0 < m) (hs : 0 < s)
    (hμ : ∀ f : ℕ → ℝ, expectation p f = bitRealExpect μ (fun i => f i.val))
    (f : Outer × Local → ℝ) :
    expectation (draws (c,p)) f =
      bitRealExpect (drawFrom (weightedOuter μ hm) hs) (f ∘ drawCode E) := by
  rw [draws_expect_exact]
  change originalMean (c,p) f =
    bitRealExpect ((weightedOuter μ hm).bind (fun j => perOuterDraw j hs)) (f ∘ drawCode E)
  rw [bitRealExpect_bind]
  simp_rw [conditional_mean E]
  exact (outerMean_exact E p μ hm hμ (fun j => conditionalMean c j f)).symm

end

end HaltingLCS.NativeCVYIndexedLaw

#print axioms HaltingLCS.NativeCVYIndexedLaw.draws_fullLaw
