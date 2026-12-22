module

public import Papers.LowTotalDegree.ProjectionPCPShortGameLaw
import Mathlib.Tactic

/-! Transport finite mixed strategies to the full raw question types,
while preserving the rejection mean exactly. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPShortFiniteAdapter

open Finset Matrix Cslib.Quantum
open ProjectionPCPShortTables ProjectionPCPShortVerifier ProjectionPCPShortStrategy
open ProjectionPCPShortGameLaw
open scoped BigOperators ComplexOrder Kronecker

def toPOVM {A D : Type} [Fintype A] [Fintype D] [DecidableEq D]
    (P : QuantumParallelRepetition.POVM A D) : POVM A D :=
  ⟨P.effect, P.positive, P.complete⟩

open Classical in
def completeOn {Q A D : Type} [Fintype A] [Fintype D] [DecidableEq D]
    (names : Finset Q) (P : ↥names → QuantumParallelRepetition.POVM A D) (a₀ : A) (q : Q) :
    POVM A D :=
  if h : q ∈ names then toPOVM (P ⟨q, h⟩) else POVM.const a₀

theorem completeOn_support {Q A D : Type} [Fintype A] [Fintype D] [DecidableEq D]
    (names : Finset Q) (P : ↥names → QuantumParallelRepetition.POVM A D) (a₀ : A)
    (q : ↥names) : completeOn names P a₀ q.val = toPOVM (P q) := by
  unfold completeOn
  rw [dite_eq_left q.property]

section Generic

variable {N : Type} {I : N → Type}
variable {l : Finset (AliceQuestion I)} {r : Finset (Coordinate I)}
variable {G : QuantumParallelRepetition.Game (↥l) (↥r) (Fin 4) Bit}
variable (T : QuantumParallelRepetition.Strategy G)

def extendFinite : Strategy I T.Alice T.Bob where
  state := T.state.matrix
  positive := T.state.positive
  normalized := T.state.trace_one
  alice := completeOn l T.aliceMeasurement 0
  bob := completeOn r T.bobMeasurement 0

theorem accepted_plus_error
    (hp : ∀ (x : ↥l) (y : ↥r) a b, G.predicate x y a b = true ↔ projectedBit x.val y.val a = b)
    (x : ↥l) (y : ↥r) :
    visibleError (extendFinite T) (x.val, y.val) +
      (∑ a : Fin 4, ∑ b : Bit,
        if G.predicate x y a b = true then T.outcomeProbability x y a b else 0) = 1 := by
  classical
  unfold visibleError
  change MixedBlock.prob T.state.matrix (completeOn l T.aliceMeasurement 0 x.val)
      (completeOn r T.bobMeasurement 0 y.val) (fun a b => projectedBit x.val y.val a ≠ b) +
      _ = 1
  rw [completeOn_support l T.aliceMeasurement 0 x, completeOn_support r T.bobMeasurement 0 y]
  simp only [MixedBlock.prob, toPOVM]
  rw [← sum_add_distrib]
  calc
    _ = ∑ a : Fin 4, ∑ b : Bit, T.outcomeProbability x y a b := by
      apply sum_congr rfl
      intro a _
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro b _
      have htrace :
          (((T.aliceMeasurement x).effect a ⊗ₖ (T.bobMeasurement y).effect b) *
            T.state.matrix).trace.re = T.outcomeProbability x y a b := by
        exact congrArg Complex.re (Matrix.trace_mul_comm (T.jointEffect x y a b) T.state.matrix)
      by_cases h : projectedBit x.val y.val a = b
      · simp [h, (hp x y a b).mpr h]
      · simp [h, mt (hp x y a b).mp h, htrace]
    _ = 1 := T.outcomeProbability_normalized x y

theorem finite_score_eq
    (hp : ∀ (x : ↥l) (y : ↥r) a b, G.predicate x y a b = true ↔ projectedBit x.val y.val a = b) :
    (∑ x : ↥l, ∑ y : ↥r, G.questionWeight x y *
      visibleError (extendFinite T) (x.val, y.val)) = 1 - T.winProbability := by
  apply (eq_sub_iff_add_eq).2
  unfold QuantumParallelRepetition.Strategy.winProbability
  rw [← sum_add_distrib]
  calc
    _ = ∑ x : ↥l, ∑ y : ↥r, G.questionWeight x y * 1 := by
      apply sum_congr rfl
      intro x _
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro y _
      rw [← mul_add, accepted_plus_error T hp x y]
    _ = 1 := by simpa only [mul_one] using G.weight_normalized

end Generic

end Papers.LowTotalDegree.ProjectionPCPShortFiniteAdapter
