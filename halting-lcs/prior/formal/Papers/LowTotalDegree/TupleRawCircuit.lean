module

public import Papers.LowTotalDegree.TupleOrderedCircuit
import Mathlib.Tactic

/-! The ordered gate-list format of a source circuit, with raw natural-number
indices. The gate tags mirror the Boolean primitive operations in the
decoupled circuit describer. The adapter pads to the public gate count and
uses fixed defaults on malformed references. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

inductive RawClauseGate where
  | input (i : ℕ)
  | constant (b : Bool)
  | and (a b : ℕ)
  | or (a b : ℕ)
  | not (a : ℕ)
  deriving DecidableEq, Inhabited

namespace RawClauseGate

def valid (g : RawClauseGate) (n j : ℕ) : Prop :=
  match g with
  | .input i => i < n
  | .constant _ => True
  | .and a b | .or a b => a < j ∧ b < j
  | .not a => a < j

/-- Guard every supplied index before constructing a dependent reference. -/
def guarded (g : RawClauseGate) (n j : ℕ) : OrderedGate n j :=
  match g with
  | .input i => if hi : i < n then .input ⟨i, hi⟩ else .constant false
  | .constant b => .constant b
  | .and a b => if h : a < j ∧ b < j then .and ⟨a, h.1⟩ ⟨b, h.2⟩ else .constant false
  | .or a b => if h : a < j ∧ b < j then .or ⟨a, h.1⟩ ⟨b, h.2⟩ else .constant false
  | .not a => if h : a < j then .not ⟨a, h⟩ else .constant false

def eval (g : RawClauseGate) (x p : ℕ → Bool) : Bool :=
  match g with
  | .input i => x i
  | .constant b => b
  | .and a b => p a && p b
  | .or a b => p a || p b
  | .not a => !p a

theorem guarded_eval {n j : ℕ} (g : RawClauseGate) (hg : g.valid n j)
    (x : Fin n → Bool) (p : Fin j → Bool) :
    (g.guarded n j).eval x p =
      g.eval (fun i => if hi : i < n then x ⟨i, hi⟩ else false)
        (fun i => if hi : i < j then p ⟨i, hi⟩ else false) := by
  cases g <;> simp_all [valid, guarded, eval, OrderedGate.eval]

/-- Last-gate semantics of the source list. Earlier out-of-range references
are treated as false, as in a conventional gate-list evaluator. -/
def valueAt (gs : List RawClauseGate) (x : ℕ → Bool) (j : ℕ) : Bool :=
  (gs.getD j (.constant false)).eval x
    (fun i => if _h : i < j then valueAt gs x i else false)
termination_by j

theorem valueAt_eq (gs : List RawClauseGate) (x : ℕ → Bool) (j : ℕ) :
    valueAt gs x j = (gs.getD j (.constant false)).eval x
      (fun i => if _h : i < j then valueAt gs x i else false) := by
  rw [valueAt]

def evalList (gs : List RawClauseGate) (x : ℕ → Bool) : Bool :=
  if gs.isEmpty then false else valueAt gs x (gs.length - 1)

def ValidList (gs : List RawClauseGate) (n : ℕ) : Prop :=
  ∀ j, j < gs.length → (gs.getD j (.constant false)).valid n j

/-- Pad unused slots by false gates. For a well-formed source circuit the
designated output is the original last gate, even after padding. -/
def compile (gs : List RawClauseGate) (n s : ℕ) (hs : 0 < s) : OrderedCircuit n s where
  gates j := (gs.getD j.val (.constant false)).guarded n j.val
  output := if h : 0 < gs.length ∧ gs.length ≤ s then
    ⟨gs.length - 1, by omega⟩ else ⟨0, hs⟩

theorem compile_valueAt_exact {n s : ℕ} (hs : 0 < s)
    (gs : List RawClauseGate) (hg : ValidList gs n) (x : Fin n → Bool)
    (j : Fin s) (hj : j.val < gs.length) :
    (compile gs n s hs).valueAt x j =
      valueAt gs (fun i => if hi : i < n then x ⟨i, hi⟩ else false) j.val := by
  let X (i : ℕ) := if hi : i < n then x ⟨i, hi⟩ else false
  have hyp (k : ℕ) : ∀ j : Fin s, j.val = k → j.val < gs.length →
      (compile gs n s hs).valueAt x j = valueAt gs X j.val := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro j hj hl
      rw [OrderedCircuit.valueAt_eq, valueAt_eq]
      change ((gs.getD j.val (.constant false)).guarded n j.val).eval x _ = _
      rw [guarded_eval _ (hg _ hl)]
      apply congrArg ((gs.getD j.val (.constant false)).eval X)
      funext i
      by_cases hi : i < j.val
      · simp only [dite_eq_left hi]
        exact ih i (hj ▸ hi) (OrderedCircuit.earlier j ⟨i, hi⟩) rfl (hi.trans hl)
      · simp [hi]
  exact hyp _ j rfl hj

theorem compile_output_exact {n s : ℕ} (hs : 0 < s)
    (gs : List RawClauseGate) (hg : ValidList gs n) (hn : 0 < gs.length) (hl : gs.length ≤ s)
    (x : Fin n → Bool) :
    (compile gs n s hs).eval x =
      evalList gs (fun i => if hi : i < n then x ⟨i, hi⟩ else false) := by
  have hne : gs ≠ [] := by intro h; simp [h] at hn
  have hj : (compile gs n s hs).output.val = gs.length - 1 := by
    simp [compile, hn, hl]
  rw [OrderedCircuit.eval, compile_valueAt_exact hs gs hg _ _ (by rw [hj]; omega), hj]
  cases gs with
  | nil => contradiction
  | cons => rfl

end RawClauseGate

/-- The compiled source accepts exactly the same clauses as the padded
Appendix C gate-check on the original primary inputs. -/
theorem raw_lowered_satisfies_iff {s : ℕ} (m : Fin 5 → ℕ) (hs : 0 < s)
    (gs : List RawClauseGate) (hg : RawClauseGate.ValidList gs (clauseInputCount m))
    (hn : 0 < gs.length) (hl : gs.length ≤ s)
    (a : (i : Fin 5) → (Fin (m i) → Bool) → Bool) :
    (canonicalFiveLayout m s).satisfies
      ((RawClauseGate.compile gs (clauseInputCount m) s hs).toCheck
        (by unfold clauseInputCount; omega)) a ↔
    ∀ x : Fin (clauseInputCount m) → Bool,
      RawClauseGate.evalList gs
        (fun i => if hi : i < clauseInputCount m then x ⟨i, hi⟩ else false) = true →
      ∃ i, a i (fun k => x (Fin.castAdd 5 (finSigmaFinEquiv ⟨i, k⟩))) =
        x (Fin.natAdd (∑ j, m j) i) := by
  rw [lowered_satisfies_iff]
  simp only [sourceCircuitSatisfies, RawClauseGate.compile_output_exact hs gs hg hn hl]

end Papers.LowTotalDegree.Tuple
