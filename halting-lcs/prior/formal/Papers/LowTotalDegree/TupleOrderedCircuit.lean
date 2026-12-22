module

public import Papers.LowTotalDegree.TupleAnswerVerifier
import Mathlib.Tactic

/-! Adapter from a topologically ordered Boolean circuit to the gate-check
representation of Appendix C. Input wires precede gate outputs. Repeated
references and ignored inputs do not introduce any extra gate checks. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

inductive OrderedGate (n j : ℕ) where
  | input (i : Fin n)
  | constant (b : Bool)
  | and (a b : Fin j)
  | or (a b : Fin j)
  | not (a : Fin j)
  deriving DecidableEq

namespace OrderedGate

variable {n j : ℕ}

def eval (g : OrderedGate n j) (x : Fin n → Bool) (v : Fin j → Bool) : Bool :=
  match g with
  | .input i => x i
  | .constant b => b
  | .and a b => v a && v b
  | .or a b => v a || v b
  | .not a => !(v a)

/-- The two input coordinates and the local fan-in-two gate. -/
def checkedInputs {I : Type} (g : OrderedGate n j) (zero : I)
    (xi : Fin n → I) (vi : Fin j → I) : I × I × (Bool → Bool → Bool) :=
  match g with
  | .input i => (xi i, zero, fun x _ => x)
  | .constant b => (zero, zero, fun _ _ => b)
  | .and a b => (vi a, vi b, (· && ·))
  | .or a b => (vi a, vi b, (· || ·))
  | .not a => (vi a, zero, fun x _ => !x)

theorem checkedInputs_eval {I : Type} (g : OrderedGate n j) (zero : I)
    (xi : Fin n → I) (vi : Fin j → I) (z : I → Bool) :
    let q := g.checkedInputs zero xi vi
    q.2.2 (z q.1) (z q.2.1) = g.eval (z ∘ xi) (z ∘ vi) := by
  cases g <;> rfl

end OrderedGate

/-- The designated output can precede ignored trailing gates. This supports
padding to a public number of gate slots. -/
structure OrderedCircuit (n s : ℕ) where
  gates : ∀ j : Fin s, OrderedGate n j.val
  output : Fin s

namespace OrderedCircuit

variable {n s : ℕ}

def earlier (j : Fin s) (i : Fin j.val) : Fin s :=
  ⟨i.val, i.isLt.trans j.isLt⟩

/-- Values of an acyclic circuit, with structural recursion justified by its
strictly earlier gate references. This specification does not assert a
runtime bound for recomputing these values as a function. -/
def valueAt (C : OrderedCircuit n s) (x : Fin n → Bool) (j : Fin s) : Bool :=
  (C.gates j).eval x (fun i => C.valueAt x (earlier j i))
termination_by j.val
decreasing_by exact i.isLt

theorem valueAt_eq (C : OrderedCircuit n s) (x : Fin n → Bool) (j : Fin s) :
    C.valueAt x j = (C.gates j).eval x (fun i => C.valueAt x (earlier j i)) := by
  rw [valueAt]

def eval (C : OrderedCircuit n s) (x : Fin n → Bool) : Bool := C.valueAt x C.output

abbrev inputWire (s : ℕ) (i : Fin n) : Fin (n + s) := Fin.castAdd s i
abbrev valueWire (n : ℕ) (i : Fin s) : Fin (n + s) := Fin.natAdd n i

/-- Local circuit metadata can be lowered by processing each gate once.
A fixed valid input is used only for ignored inputs. -/
def gateRecord (C : OrderedCircuit n s) (hn : 0 < n) (j : Fin s) :
    Fin (n + s) × Fin (n + s) × (Bool → Bool → Bool) :=
  (C.gates j).checkedInputs (inputWire s ⟨0, hn⟩) (inputWire s) (valueWire n ∘ earlier j)

def toCheck (C : OrderedCircuit n s) (hn : 0 < n) : CircuitCheck (Fin (n + s)) s where
  wire j := Fin.cases (C.gateRecord hn j).1 (Fin.cases (C.gateRecord hn j).2.1
    (fun _ => valueWire n j))
  gate j := (C.gateRecord hn j).2.2
  output := valueWire n C.output

/-- Every checking equation is precisely the corresponding gate recurrence. -/
theorem toCheck_gateRule (C : OrderedCircuit n s) (hn : 0 < n) (z : Fin (n + s) → Bool)
    (j : Fin s) :
    (C.toCheck hn).gate j (z ((C.toCheck hn).wire j 0)) (z ((C.toCheck hn).wire j 1)) =
      (C.gates j).eval (z ∘ inputWire s) (fun i => z (valueWire n (earlier j i))) := by
  exact (C.gates j).checkedInputs_eval _ _ _ z

/-- The satisfying extension assigns the true intermediate values. -/
def extension (C : OrderedCircuit n s) (x : Fin n → Bool) : Fin (n + s) → Bool :=
  Fin.addCases x (C.valueAt x)

@[simp] theorem extension_input (C : OrderedCircuit n s) (x : Fin n → Bool) (i : Fin n) :
    C.extension x (inputWire s i) = x i := Fin.addCases_left _

@[simp] theorem extension_value (C : OrderedCircuit n s) (x : Fin n → Bool) (i : Fin s) :
    C.extension x (valueWire n i) = C.valueAt x i := Fin.addCases_right _

theorem extension_accepts (C : OrderedCircuit n s) (hn : 0 < n) (x : Fin n → Bool)
    (hp : C.eval x = true) : (C.toCheck hn).accepts (C.extension x) := by
  refine ⟨?_, ?_⟩
  · simpa only [toCheck, extension_value, eval] using hp
  · intro j
    rw [toCheck_gateRule]
    change C.extension x (valueWire n j) = _
    rw [extension_value, valueAt_eq]
    congr 1
    · funext i; exact (extension_input C x i).symm
    · funext i; exact (extension_value C x (earlier j i)).symm

/-- Any consistent submitted gate witness is forced to be the true evaluation.
The proof uses strict predecessor order; no SAT assumption is required. -/
theorem forced_values (C : OrderedCircuit n s) (hn : 0 < n) (z : Fin (n + s) → Bool)
    (hz : ∀ j, z ((C.toCheck hn).wire j 2) =
      (C.toCheck hn).gate j (z ((C.toCheck hn).wire j 0)) (z ((C.toCheck hn).wire j 1))) :
    ∀ j, z (valueWire n j) = C.valueAt (z ∘ inputWire s) j := by
  have hel (p : ℕ) : ∀ j : Fin s, j.val = p →
      z (valueWire n j) = C.valueAt (z ∘ inputWire s) j := by
    induction p using Nat.strong_induction_on with
    | ind p ih =>
      intro j hj
      have h := hz j
      change z (valueWire n j) = _ at h
      rw [toCheck_gateRule] at h
      refine h.trans ?_
      rw [valueAt_eq]
      apply congrArg ((C.gates j).eval (z ∘ inputWire s))
      funext i
      exact ih i.val (hj ▸ i.isLt) (earlier j i) rfl
  exact fun j => hel j.val j rfl

/-- Exact Boolean semantics of the lowering: same accepted primary inputs,
whether computed by the ordered circuit or witnessed by the gate-check. -/
theorem exists_check_iff (C : OrderedCircuit n s) (hn : 0 < n) (x : Fin n → Bool) :
    (∃ z : Fin (n + s) → Bool, z ∘ inputWire s = x ∧ (C.toCheck hn).accepts z) ↔
      C.eval x = true := by
  constructor
  · rintro ⟨z, hz, ha⟩
    have hval := C.forced_values hn z ha.2 C.output
    rw [hz] at hval
    exact hval.symm.trans ha.1
  · intro h
    exact ⟨C.extension x, funext (extension_input C x), C.extension_accepts hn x h⟩

end OrderedCircuit
variable {s : ℕ}

/-- Number of primary inputs: five consecutive addresses, then five signs. -/
abbrev clauseInputCount (m : Fin 5 → ℕ) : ℕ := (∑ i, m i) + 5

/-- Clause satisfaction expressed directly on the Boolean source circuit.
Its input layout is the ordered concatenation of the five address blocks
and then their five literal signs. -/
def sourceCircuitSatisfies (m : Fin 5 → ℕ) (C : OrderedCircuit (clauseInputCount m) s)
    (a : (i : Fin 5) → (Fin (m i) → Bool) → Bool) : Prop :=
  ∀ x : Fin (clauseInputCount m) → Bool, C.eval x = true →
    ∃ i, a i (fun k => x (Fin.castAdd 5 (finSigmaFinEquiv ⟨i, k⟩))) =
      x (Fin.natAdd (∑ j, m j) i)

theorem lowered_satisfies_iff (m : Fin 5 → ℕ) (C : OrderedCircuit (clauseInputCount m) s)
    (a : (i : Fin 5) → (Fin (m i) → Bool) → Bool) :
    (canonicalFiveLayout m s).satisfies (C.toCheck (by unfold clauseInputCount; omega)) a ↔
      sourceCircuitSatisfies m C a := by
  let hn : 0 < clauseInputCount m := by unfold clauseInputCount; omega
  constructor
  · intro ha x hx
    have hg := ha (C.extension x) (C.extension_accepts hn x hx)
    simpa only [canonicalFiveLayout, Function.comp_def, OrderedCircuit.extension_input] using hg
  · intro ha z hz
    have hx := (C.exists_check_iff hn (z ∘ OrderedCircuit.inputWire s)).mp ⟨z, rfl, hz⟩
    exact ha _ hx

end Papers.LowTotalDegree.Tuple
