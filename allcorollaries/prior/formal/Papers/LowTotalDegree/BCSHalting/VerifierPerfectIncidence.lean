module

public import Papers.LowTotalDegree.BCSHalting.ThreeVariableVerifierCore
public import Papers.LowTotalDegree.BCSHalting.PerfectIncidence

/-! A projective common refinement for every visible row produces a
perfect strategy. When several hidden samples give the same visible row,
only one witness is selected, and it works for all three variables. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.VerifierPerfectIncidence

open QuantumParallelRepetition SampledComparisonGame ThreeVariableVerifierCore ProjectiveLegalRows
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {m : ℕ}

theorem povm_ext {P Q : POVM A (Fin m)} (h : ∀ a, P.effect a = Q.effect a) : P = Q := by
  cases P
  cases Q
  congr
  exact funext h

open Classical in
theorem push_comp (P : POVM A (Fin m)) (f : A → B) (g : B → C) :
    OutcomeRelabel.pushPOVM (OutcomeRelabel.pushPOVM P f) g =
      OutcomeRelabel.pushPOVM P (g ∘ f) := by
  apply povm_ext
  intro c
  exact congrArg (fun M : Cslib.Quantum.Measurement C (Matrix (Fin m) (Fin m) ℂ) => M.effect c)
    (Cslib.Quantum.Measurement.map_map (asMeasurement _) f g)

open Classical in
theorem push_mul_effect_zero (P : POVM A (Fin m))
    (hP : ∀ a, P.effect a * P.effect a = P.effect a) (f : A → B) (a : A) (b : B)
    (h : f a ≠ b) : (OutcomeRelabel.pushPOVM P f).effect b * P.effect a = 0 := by
  change (∑ c ∈ Finset.univ.filter (fun c => f c = b), P.effect c) * P.effect a = 0
  rw [Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro c hc
  have hc' : c ≠ a := fun he => h (he ▸ (Finset.mem_filter.mp hc).2)
  exact Cslib.Quantum.Measurement.IsProjective.mul_eq_zero (M := asMeasurement P) hP hc'

def HasRow (Q : V → POVM Bool (Fin m)) (e : Equation V) : Prop :=
  ∃ P : POVM Answer (Fin m), ∀ i a b, parity3 a ≠ e.2 ∨ responseAtSlot a i ≠ b →
    (Q (e.1 i)).effect b * P.effect a = 0

omit [Fintype V] in
theorem hasRow_of_push (Q : V → POVM Bool (Fin m)) (e : Equation V)
    (P : POVM A (Fin m)) (hP : ∀ a, P.effect a * P.effect a = P.effect a) (f : A → Answer)
    (hlegal : ∀ a, parity3 (f a) = e.2)
    (hQ : ∀ i, Q (e.1 i) = OutcomeRelabel.pushPOVM P (fun a => responseAtSlot (f a) i)) :
    HasRow Q e := by
  let M := OutcomeRelabel.pushPOVM P f
  refine ⟨M, fun i a bit hbad => ?_⟩
  rcases hbad with hbad | hbad
  · rw [pushed_illegal_zero P f (fun a => parity3 a = e.2) hlegal a hbad, mul_zero]
  · rw [hQ]
    change (OutcomeRelabel.pushPOVM P ((fun a => responseAtSlot a i) ∘ f)).effect bit * _ = _
    rw [← push_comp P f (fun a => responseAtSlot a i)]
    exact push_mul_effect_zero M (pushed_idempotent P hP f) _ _ _ hbad

open Classical in
theorem sampler_perfect {M : Sampler I V} (hm : 0 < m)
    (Q : V → POVM Bool (Fin m)) (hM : ∀ i, 0 < M.mass i → HasRow Q (M.row i)) :
    ∃ S : Strategy (ThreeVariableVerifierCore.game M), S.winProbability = 1 := by
  let P (e : Equation V) : POVM Answer (Fin m) :=
    if h : HasRow Q e then h.choose
    else OutcomeRelabel.pushPOVM (Q (e.1 0)) (fun _ => (false, false, false))
  apply PerfectIncidence.exists_perfect_of_transposed_rows hm _ P Q
  intro e v a bit hv hrej
  unfold ThreeVariableVerifierCore.game pushedWeight at hv
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hv)
  have hi₁ : M.row i = e ∧ (M.row i).1 (M.slot i) = v := by
    by_contra hn
    exact hi (ite_eq_right hn)
  have hi₂ : 0 < M.mass i := by
    rw [ite_eq_left hi₁] at hi
    exact lt_of_le_of_ne (M.nonneg i) hi.symm
  obtain ⟨rfl, rfl⟩ := hi₁
  have hrow := hM i hi₂
  simp only [P, dite_eq_left hrow]
  apply hrow.choose_spec
  by_contra! hc
  have he := accept_slot_eq _ (M.distinct i) (M.slot i) a bit
  have ha : accept (M.row i) ((M.row i).1 (M.slot i)) a bit = true :=
    he.trans (decide_eq_true (by tauto))
  exact (Bool.false_ne_true (hrej.symm.trans ha))

end Papers.LowTotalDegree.BCSHalting.VerifierPerfectIncidence
