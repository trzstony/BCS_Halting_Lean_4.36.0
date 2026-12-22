import NativePromisePrimcodable
import NativeNumericPromiseHardness
import NativeIndexedDataSemidecision

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace HaltingLCS.NativeGridFeasibility.LiteralWire
open IndexedData
open Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition

noncomputable section

theorem accepts_attained_perfect (L : List Row) {h : 0 < L.length}
    (T : Strategy (numericGame L h)) (hp : T.winProbability = 1) :
    indexedAccepts L := by
  unfold indexedAccepts
  rw [value_eq L h]
  have hv : T.winProbability ≤ entangledValue (numericGame L h) :=
    le_csSup (winProbabilities_bddAbove (numericGame L h))
      (show T.winProbability ∈ Set.range Strategy.winProbability from ⟨T,rfl⟩)
  linarith only [hv,hp]

theorem accepts_operator_solution (L : List Row) (h : 0 < L.length)
    (hD : DistinctRows L) {d : ℕ} (hd : 0 < d) (S : NumericOperatorSolution L d) :
    indexedAccepts L := by
  obtain ⟨T,hT⟩ := operator_numericPerfect S h hD hd
  exact accepts_attained_perfect L T hT

theorem rejects_bounded_value (L : List Row) (h : 0 < L.length)
    (hv : entangledValue (numericGame L h) ≤ (9135/10000 : ℝ)) :
    ¬ indexedAccepts L := by
  unfold indexedAccepts
  rw [value_eq L h]
  linarith only [hv]

/-- Transfer the natural-language recognizer reduction to any primitive
recursive input coding, without imposing a polynomial encoding bridge. -/
theorem numeric_promise_reHard {α : Type} [Primcodable α] {P : α → Prop} (hP : REPred P) :
    ∃ reduce : α → List Row, Computable reduce ∧
      ∀ x, DistinctRows (reduce x) ∧ ∃ h : 0 < (reduce x).length,
        (P x → ∃ d, 0 < d ∧ Nonempty (NumericOperatorSolution (reduce x) d)) ∧
        (P x → ∃ T : Strategy (numericGame (reduce x) h), T.winProbability = 1) ∧
        (¬ P x → entangledValue (numericGame (reduce x) h) ≤ (9135/10000 : ℝ)) := by
  obtain ⟨Q,hq,hsem⟩ := HaltingLCS.re_wire_extension hP
  obtain ⟨reduce,hrc,hs⟩ := numeric_promise_reHard_nat hq
  refine ⟨reduce ∘ Encodable.encode, hrc.comp Computable.encode, ?_⟩
  intro x
  obtain ⟨hv,h,hos,hp,hn⟩ := hs (Encodable.encode x)
  exact ⟨hv,h,hos ∘ (hsem x).mpr,hp ∘ (hsem x).mpr,fun hx => hn (hx ∘ (hsem x).mp)⟩

/-- Promise RE-completeness for explicitly listed three-variable systems.
The same separator accepts an attained perfect finite-dimensional strategy or
a finite operator solution, and rejects every valid 0.9135 no-instance. -/
theorem listed_three_variable_promise_re_complete :
    (∃ recognizes : List Row → Prop, REPred recognizes ∧
      ∀ (L : List Row) (h : 0 < L.length), DistinctRows L →
        ((∃ T : Strategy (numericGame L h), T.winProbability = 1) → recognizes L) ∧
        ((∃ d, 0 < d ∧ Nonempty (NumericOperatorSolution L d)) → recognizes L) ∧
        (entangledValue (numericGame L h) ≤ (9135/10000 : ℝ) → ¬ recognizes L)) ∧
    ∀ {α : Type} [Primcodable α] (P : α → Prop), REPred P →
      ∃ reduce : α → List Row, Computable reduce ∧
        ∀ x, DistinctRows (reduce x) ∧ ∃ h : 0 < (reduce x).length,
          (P x → ∃ d, 0 < d ∧ Nonempty (NumericOperatorSolution (reduce x) d)) ∧
          (P x → ∃ T : Strategy (numericGame (reduce x) h), T.winProbability = 1) ∧
          (¬ P x → entangledValue (numericGame (reduce x) h) ≤ (9135/10000 : ℝ)) := by
  constructor
  · refine ⟨indexedAccepts,indexedAccepts_re,?_⟩
    intro L h hD
    refine ⟨?_,?_,rejects_bounded_value L h⟩
    · rintro ⟨T,hT⟩
      exact accepts_attained_perfect L T hT
    · rintro ⟨d,hd,⟨S⟩⟩
      exact accepts_operator_solution L h hD hd S
  · intro α _ P hP
    exact numeric_promise_reHard hP

end
end HaltingLCS.NativeGridFeasibility.LiteralWire

#print axioms HaltingLCS.NativeGridFeasibility.LiteralWire.listed_three_variable_promise_re_complete
