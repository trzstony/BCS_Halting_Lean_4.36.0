import NativeRevisionOperatorLocal
import NativeRevisionOperatorTransport
import OperatorTransport

/-! Direct reflection gap for the exact compact array, via generic
transport and the common source-law certificate (not game rounding).
The fidelity fields are explicit, so this does not depend on a
particular native presentation or on a redundant bundled namespace. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
namespace HaltingLCS.NativeRevisionOperator
open Papers.LowTotalDegree.BCSHalting SlofstraSixRows BaseRestrictionGap
open HaltingLCS.LocalWeighted
open HaltingLCS.ConcreteBaseLayout HaltingLCS.ExplicitCompiler
open scoped BigOperators
noncomputable section
/-- One exact output list: finite-dimensional reflection completeness, or
a uniform mean ordered row-defect bound for every reflection assignment. -/
inductive OperatorPromise (out : Array BaseRow) (gap : ℝ) (yes : Prop) : Prop
  | intro (B : ℕ) (fit : Fits out B) (sorted : Sorted out)
      (N : Nonempty (Fin out.size)) :
      (yes → ∃ d, 0 < d ∧ Nonempty (BaseGame.OperatorSolution
        (ConcreteBaseLayout.layout out B fit sorted) d)) →
      (¬ yes → ∀ (d : Type) [Fintype d] [DecidableEq d] [Nonempty d]
        (Z : Fin B → U d), (∀ v, Z v * Z v = 1) →
        gap ≤ (∑ i : Fin out.size, rowDefect Z (varAt out B fit i)
          ((ConcreteBaseLayout.layout out B fit sorted).rhs i)) / out.size) →
      OperatorPromise out gap yes

variable {I R d : Type} [DecidableEq I] [Fintype I] [DecidableEq R] [Fintype R]
variable [Fintype d] [DecidableEq d] [Nonempty d]
variable (rels : R → HaltingGroupWitness.Word I) (W : HaltingGroupWitness.Word I)
variable (ν : R → ℚ) (hν : ∀ r, 0 < ν r)
variable (rows : Array BaseRow) (B : ℕ) (fit : Fits rows B) (sorted : Sorted rows)
variable (e : Fin rows.size ≃ uniformRow rels W ν)
variable (name : Fin B ↪ GlobalVar rels W)
variable (hs : ∀ i, ((ConcreteBaseLayout.layout rows B fit sorted).support i).map name =
  (uniformLayout rels W ν).support (e i))
variable (hb : ∀ i, (ConcreteBaseLayout.layout rows B fit sorted).rhs i =
  (uniformLayout rels W ν).rhs (e i))

include hν hs hb
/-- The exact numerical row-array mean. Every source occurrence
is matched by the supplied fidelity certificate. -/
theorem active_operator_gap (hν₁ : ∑ r, ν r = 1) (δ : ℝ) (hδ : 0 < δ)
    (Z : Fin B → U d) (hZ : ∀ v, Z v * Z v = 1)
    (hRel : ∀ r, (rels r).length ≤ 5) (hW : W.length ≤ 5)
    (hMean : ∀ u : I → U d,
      1 / 2 ≤ hsDistance (HaltingGroupWitness.value u W) 1 →
      δ ≤ ∑ k, (ν k : ℝ) * hsDistance (HaltingGroupWitness.value u (rels k)) 1 ^ 2) :
    min (δ / 2) (1 / 16) / (8 * (uniformBound 5 : ℝ)^3) <
      (∑ i : Fin rows.size,
        rowDefect Z (varAt rows B fit i) ((ConcreteBaseLayout.layout rows B fit sorted).rhs i)) /
        rows.size := by
  classical
  rw [exact_normalized_defect_transport (uniformLayout rels W ν) rows B fit sorted
    e name hs hb Z]
  exact copied_operator_gap_any_order rels W ν hν hν₁ δ hδ
    (transportedSlots (uniformLayout rels W ν) rows B fit sorted e name hs)
    (extendReflections B name Z)
    (extendReflections_involutive B name Z hZ) hRel hW
    (hMean (originalU rels W (extendReflections B name Z)))

omit hν hs hb in
/-- The generic source gap is strictly positive whenever the mean separation
constant is positive; it has no dependence on array size or dimension. -/
theorem operator_gap_pos (δ : ℝ) (hδ : 0 < δ) :
    0 < min (δ / 2) (1 / 16) / (8 * (uniformBound 5 : ℝ)^3) := by
  have hK : (0 : ℝ) < uniformBound 5 := by
    exact_mod_cast Nat.zero_lt_of_lt (uniformBound_positive 5)
  positivity

/-- Join the source-law completeness and uniform mean separation to the
same literal compact output list. No native-emitter-specific definitions
or game-strategy soundness estimates are needed here. -/
theorem active_operator_promise (hν₁ : ∑ r, ν r = 1) (δ : ℝ) (hδ : 0 < δ)
    (yes : Prop)
    (hRel : ∀ r, (rels r).length ≤ 5) (hW : W.length ≤ 5)
    (hPositive : yes → ∃ n, 0 < n ∧
      Nonempty (BaseGame.OperatorSolution (uniformLayout rels W ν) n))
    (hNegative : ¬ yes → ∀ (D : Type) [Fintype D] [DecidableEq D] [Nonempty D]
      (u : I → U D), 1 / 2 ≤ hsDistance (HaltingGroupWitness.value u W) 1 →
      δ ≤ ∑ k, (ν k : ℝ) * hsDistance (HaltingGroupWitness.value u (rels k)) 1 ^ 2) :
    OperatorPromise rows (min (δ / 2) (1 / 16) / (8 * (uniformBound 5 : ℝ)^3)) yes := by
  let N : Nonempty (Fin rows.size) := ⟨e.symm
    (Classical.choice (uniformRowNonempty rels W ν hν))⟩
  refine OperatorPromise.intro B fit sorted N ?_ ?_
  · intro hp
    obtain ⟨n, hn, ⟨A⟩⟩ := hPositive hp
    exact ⟨n,hn,⟨HaltingLCS.Positive.renameOperator (uniformLayout rels W ν)
      (ConcreteBaseLayout.layout rows B fit sorted) e name hs hb A⟩⟩
  · intro hn D _ _ _ Z hZ
    exact le_of_lt (active_operator_gap rels W ν hν rows B fit sorted e name hs hb
      hν₁ δ hδ Z hZ hRel hW (hNegative hn D))

end
end HaltingLCS.NativeRevisionOperator
#print axioms HaltingLCS.NativeRevisionOperator.active_operator_gap
#print axioms HaltingLCS.NativeRevisionOperator.operator_gap_pos
#print axioms HaltingLCS.NativeRevisionOperator.active_operator_promise
