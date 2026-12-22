import NativeStandaloneCodeSelectedFidelity
import NativeOccurrenceRationalLaw

/-! The actual serialized word list carries the same PMF as the model.
Indicator tests turn the rational-observable identity into exact measure
equality, which then applies to arbitrary real-valued unitary defects. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 650000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false
namespace HaltingLCS.NativeStandaloneCodeOperational

open Matrix
open Papers.LowTotalDegree.BCSHalting CVY HaltingLCSCodeNamedPresentation
open CVYBase (Binary hsSq)
open NativeStandaloneCodeInput NativeStandaloneLawSmoothing
open NativeStandaloneCodeEmitter (compile)
open NativeStandaloneCodeSelectedFidelity
open NativeOccurrenceRationalLaw (FullMass wordLaw wordLaw_expectation wordLaw_support)
open NativeRootKernelChecks (Input labels)
open NativeCodeWeightedJoin (expect value totalMass)

noncomputable section

attribute [local irreducible] compile smoothInput

variable (x : Input)
variable (hn : 0 < x.2.length)
variable (hden : ∀ r ∈ x.2, 0 < r.2.2)
variable (hsum : (x.2.map (fun t => NativeKernelRealDrawLaw.value t.2)).sum = 1)
variable (hwidth : ∀ r ∈ labels x, r.length = x.1)
local notation "C" => selectedModel x hn hden hsum hwidth
local notation "E" => (compile x).2.2
local notation "g" => encodedGenerator x hn hden hsum hwidth

include hn hden hsum hwidth in
theorem fullMass : FullMass E := by
  refine ⟨?_, compiled_row_positive x hn hden⟩
  have h := compiled_mass_normalized x hn hden hsum hwidth
  simpa only [totalMass,expect,mul_one] using h

def wireLaw : PMF NativeCodeExtras.Word := wordLaw E (fullMass x hn hden hsum hwidth)

private theorem support_faithful (v : NativeCodeExtras.Word) :
    v ∈ (wireLaw x hn hden hsum hwidth).support ↔ v ∈ (E).map Prod.fst :=
  wordLaw_support _ _ _

private theorem realExpect_indicator {A : Type} [DecidableEq A] (p : PMF A) (w : A) :
    realExpect p (fun u => if u = w then 1 else 0) = (p w).toReal := by
  unfold realExpect
  rw [tsum_eq_single w]
  · simp
  · intro u h
    simp [h]

private theorem realExpect_map_indicator {A B : Type} [DecidableEq B]
    (p : PMF A) (F : A → B) (w : B) :
    realExpect (p.map F) (fun u => if u = w then 1 else 0) =
    realExpect p (fun u => if F u = w then 1 else 0) := by
  rw [realExpect_indicator,PMF.map_apply]
  rw [ENNReal.tsum_toReal_eq (fun u => by split <;> simp [PMF.apply_ne_top])]
  unfold realExpect
  apply tsum_congr
  intro u
  by_cases h : F u = w
  · simp [h]
  · simp [h,Ne.symm h]

private theorem wordLaw_rational_observable {A : Type} (l : NativeCodeWeightedJoin.Rows A)
    (H : FullMass l) (f : NativeCodeWeightedJoin.Word A → ℚ) :
    realExpect (wordLaw l H) (fun w => (f w : ℝ)) = (expect f l : ℝ) := by
  rw [wordLaw_expectation]
  unfold expect
  rw [← List.ofFn_getElem_eq_map l (fun r => value r * f r.1), List.sum_ofFn]
  simp only [Rat.cast_sum,Rat.cast_mul,List.get_eq_getElem]

/-- Exact law on physical names. Equal spelled words remain different
occurrences in the output; the PMF aggregates them only here. -/
theorem wireLaw_exact :
    wireLaw x hn hden hsum hwidth = (C).relatorLaw.map
      (fun r => r.map (Prod.map g id)) := by
  classical
  ext w
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [← realExpect_indicator _ w, ← realExpect_indicator _ w]
  let f : NativeCodeExtras.Word → ℚ := fun r => if r = w then 1 else 0
  have h := emitted_expectation x hn hden hsum hwidth f
  rw [← wordLaw_rational_observable E (fullMass x hn hden hsum hwidth) f] at h
  rw [realExpect_map_indicator]
  have hf (r : NativeCodeExtras.Word) : (f r : ℝ) = (if r = w then 1 else 0) := by
    by_cases hr : r = w <;> simp [f,hr]
  simpa only [wireLaw,hf] using h

/-- A pushforward of a finite-support PMF commutes with every real payoff,
not just the rational indicators used to prove the wire-law identity. -/
theorem realExpect_finite_push {A B : Type} (p : PMF A)
    (hp : p.support.Finite) (F : A → B) (c : B → ℝ) :
    realExpect (p.map F) c = realExpect p (c ∘ F) := by
  classical
  let s := hp.toFinset
  let t := s.image F
  have hs : p.support ⊆ s := fun a ha => hp.mem_toFinset.mpr ha
  have ht : (p.map F).support ⊆ t := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hb
    exact Finset.mem_image_of_mem F (hs ha)
  rw [realExpect_eq_sum_of_support _ _ t ht,realExpect_eq_sum_of_support _ _ s hs]
  have hm (b : B) : ((p.map F) b).toReal * c b =
      ∑ a ∈ s, if b = F a then (p a).toReal * c (F a) else 0 := by
    rw [PMF.map_apply, tsum_eq_sum (s := s)]
    · rw [ENNReal.toReal_sum,Finset.sum_mul]
      · apply Finset.sum_congr rfl
        intro a _
        split_ifs with h
        · rw [h]
        · simp
      · intro a _
        split <;> simp [PMF.apply_ne_top]
    · intro a ha
      have hz : p a = 0 := by
        simpa [PMF.mem_support_iff] using mt (@hs a) ha
      simp [hz]
  simp_rw [hm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  simp only [Finset.sum_ite_eq',Function.comp_apply]
  exact ite_eq_left (Finset.mem_image_of_mem F ha)

/-- Explicit ambient coordinates decoded from the emitted generator tag
and the emitted original row table. -/
def wireLabel (a : NativeCodeExtras.Gen) :
    Binary (NativeActualRootHonestLinear.ambientWidth (smoothInput x)) :=
  fun i => NativeBinarySelection.bitValue
    (NativeStandaloneCodeLabels.coordinate (compile x).1 a i.val)

theorem wireLabel_correct (a : (C).Gen) : wireLabel x (g a) = (C).label a := by
  funext i
  let h := NativeCompleteHonestCatalogue.emit
    (NativeCompleteHonestCatalogue.data (smoothInput x))
  have hE : (compile x).1 = h.2 := by
    unfold compile NativeStandaloneCodeEmitter.positive NativeCompleteHonestCatalogue.catalogue
    rfl
  have hbit := congrArg (fun t => NativeBinarySelection.bitValue
    (NativeStandaloneCodeLabels.coordinate t (g a) i.val)) hE
  apply hbit.trans
  exact encoded_label x hn hden hsum hwidth a i

theorem wireLaw_full (r : NativeCodeExtras.Word) :
    r ∈ (wireLaw x hn hden hsum hwidth).support ↔ r ∈ (E).map Prod.fst :=
  support_faithful x hn hden hsum hwidth r

theorem wireLaw_rational :
    CVY.Weighted.HasRationalMass (wireLaw x hn hden hsum hwidth) :=
  NativeOccurrenceRationalLaw.wordLaw_rational _ _

include hn hden hsum hwidth in
/-- Every explicitly emitted occurrence is satisfied by label evaluation
through any group homomorphism, in particular into every finite group. -/
theorem compiled_word_honest {A : Type} [Group A]
    (ρ : Multiplicative (Binary
      (NativeActualRootHonestLinear.ambientWidth (smoothInput x))) →* A)
    (r : NativeCodeExtras.WordTicket) (hr : r ∈ E) :
    CVYFullWordWalk.eval (fun a => ρ (Multiplicative.ofAdd (wireLabel x a))) r.1 = 1 := by
  have hs : r.1 ∈ (wireLaw x hn hden hsum hwidth).support :=
    (wireLaw_full x hn hden hsum hwidth r.1).mpr (List.mem_map_of_mem hr)
  rw [wireLaw_exact,PMF.mem_support_map_iff] at hs
  obtain ⟨u,hu,hr⟩ := hs
  have hEval : CVYFullWordWalk.eval (fun a => ρ (Multiplicative.ofAdd (wireLabel x a)))
      (u.map (Prod.map g id)) =
      CVYFullWordWalk.eval (fun a => ρ (Multiplicative.ofAdd ((C).label a))) u := by
    calc
      _ = CVYFullWordWalk.eval ((fun a => ρ (Multiplicative.ofAdd (wireLabel x a))) ∘ g) u :=
        NativeGeneralComparison.eval_renameWord g _ u
      _ = _ := congrArg (fun U : (C).Gen → A => CVYFullWordWalk.eval U u)
        (funext fun a => congrArg (fun c => ρ (Multiplicative.ofAdd c))
          (wireLabel_correct x hn hden hsum hwidth a))
  exact (congrArg (CVYFullWordWalk.eval (fun a => ρ (Multiplicative.ofAdd (wireLabel x a)))) hr.symm).trans
    (hEval.trans ((C).honest ρ u hu))


end
end HaltingLCS.NativeStandaloneCodeOperational

#print axioms HaltingLCS.NativeStandaloneCodeOperational.wireLaw_exact


#print axioms HaltingLCS.NativeStandaloneCodeOperational.wireLaw_full
#print axioms HaltingLCS.NativeStandaloneCodeOperational.wireLaw_rational
#print axioms HaltingLCS.NativeStandaloneCodeOperational.compiled_word_honest
