module

public import Papers.LowTotalDegree.TupleNativeRawCircuit
public import Papers.LowTotalDegree.TupleNativeSourceDescInput
public import Papers.LowTotalDegree.TupleNativeSourceNatRead
public import MIPRE.Foundations.SAT.Circuit
import Mathlib.Tactic
import Mathlib.Data.List.GetD

/-! Exact transport of the cited Cook–Levin Boolean circuit's gate list.
The order, indices, primitive operations and last-gate convention agree,
including the two formats' defaults on out-of-range references. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open MIPRE.SAT

theorem mipreSerializedData_tree (d : MIPRE.Cost.Data) : SourceTreeWord d.toBits := by
  induction d with
  | nil => exact .leaf
  | cons l r hl hr => exact .pair hl hr

theorem nativeSourceTreeSplit_mipre (d : MIPRE.Cost.Data) (tail : List Bool) :
    nativeSourceTreeSplit (d.toBits ++ tail) = some (d.toBits, tail) :=
  nativeSourceTreeSplit_exact (mipreSerializedData_tree d) tail

theorem nativeSourceTreePair_mipre (l r : MIPRE.Cost.Data) :
    nativeSourceTreePair (MIPRE.Cost.Data.cons l r).toBits = some (l.toBits, r.toBits) :=
  nativeSourceTreePair_exact (mipreSerializedData_tree l) r.toBits

theorem nativeSourceBitList_mipre (bits : MIPRE.Cost.BitStr) :
    nativeSourceBitList bits = (MIPRE.Cost.encode bits).toBits := by
  induction bits with
  | nil => rfl
  | cons b l ih =>
      change nativeSourceBitList (b :: l) =
        (MIPRE.Cost.Data.ofList MIPRE.Cost.Data.ofBool (b :: l)).toBits
      rw [nativeSourceBitList_cons, ih]
      cases b <;> rfl

/-- The describer's parameter header may be fixed once; both dynamic
question words are serialized in its original representation. -/
theorem nativeSourceDescInput_mipre {A : Type} [MIPRE.Cost.SizedEncoding A]
    (p : A) (x y : MIPRE.Cost.BitStr) :
    nativeSourceDescInput ((MIPRE.Cost.encode p).toBits, x, y) =
      (MIPRE.Cost.encode (p, x, y)).toBits := by
  simp only [nativeSourceDescInput, nativeSourceBitList_mipre, MIPRE.Cost.encode_prod,
    MIPRE.Cost.Data.toBits, List.append_assoc, List.cons_append, List.nil_append]

theorem nativeSourceBitRead_mipre (bits : MIPRE.Cost.BitStr) :
    nativeSourceBitRead (MIPRE.Cost.encode bits).toBits = some bits := by
  rw [← nativeSourceBitList_mipre, nativeSourceBitRead_exact]

theorem nativeSourceNatRead_mipre (cap n : ℕ) :
    nativeSourceNatRead (cap, (MIPRE.Cost.encode n).toBits) = some (min cap n) := by
  change nativeSourceNatRead (cap, (MIPRE.Cost.encode n.bits).toBits) = _
  rw [← nativeSourceBitList_mipre, nativeSourceNatRead_exact]

/-- The first and second serialized children of the actual MIPRE output
are its public arity and its gate-list tree. -/
theorem nativeSourceCircuitPair_mipre (C : Circuit) :
    nativeSourceTreePair (MIPRE.Cost.encode C).toBits =
      some ((MIPRE.Cost.encode C.inputs).toBits, (MIPRE.Cost.encode C.gates).toBits) :=
  nativeSourceTreePair_mipre (MIPRE.Cost.encode C.inputs) (MIPRE.Cost.encode C.gates)

def mipreRawGate : Gate → RawClauseGate
  | .input i => .input i
  | .const b => .constant b
  | .and i j => .and i j
  | .or i j => .or i j
  | .not i => .not i

def mipreRawGates (C : Circuit) : List RawClauseGate := C.gates.map mipreRawGate

def mipreNativeGates (C : Circuit) : List NativeRawClauseGate :=
  (mipreRawGates C).map nativeRawClauseGateCode

theorem mipreRawGate_eval (g : Gate) (x : ℕ → Bool) (vals : List Bool) :
    (mipreRawGate g).eval x (fun i => vals.getD i false) = g.eval x vals := by
  cases g <;> rfl

theorem mipreRawGates_length (C : Circuit) : (mipreRawGates C).length = C.size :=
  List.length_map mipreRawGate

theorem mipreRawGates_valid (C : Circuit) (hC : C.WellFormed) :
    RawClauseGate.ValidList (mipreRawGates C) C.inputs := by
  intro j hj
  have hi : j < C.gates.length := by simpa only [mipreRawGates,List.length_map] using hj
  have hr (u : ℕ) : u ∈ C.gates[j].refs → u < j := hC.refs_lt j hi u
  have hg : C.gates[j] ∈ C.gates := List.getElem_mem hi
  change ((C.gates.map mipreRawGate).getD j (mipreRawGate (.const false))).valid C.inputs j
  rw [List.getD_map, List.getD_eq_getElem C.gates (.const false) hi]
  cases hgate : C.gates[j] with
  | input i =>
      exact hC.inputs_lt i (hgate ▸ hg)
  | const b => exact True.intro
  | and u v =>
      exact ⟨hr u (by simp [hgate, Gate.refs]),
        hr v (by simp [hgate, Gate.refs])⟩
  | or u v =>
      exact ⟨hr u (by simp [hgate, Gate.refs]),
        hr v (by simp [hgate, Gate.refs])⟩
  | not u => exact hr u (by simp only [hgate, Gate.refs, List.mem_singleton])

theorem mipreRawGates_valueAt (C : Circuit) (x : ℕ → Bool) (j : ℕ) :
    RawClauseGate.valueAt (mipreRawGates C) x j = C.valueAt x j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
      rw [RawClauseGate.valueAt_eq, Circuit.valueAt_eq]
      change ((C.gates.map mipreRawGate).getD j (mipreRawGate (.const false))).eval x _ = _
      rw [List.getD_map, ← mipreRawGate_eval]
      apply congrArg ((mipreRawGate (C.gates.getD j (.const false))).eval x)
      funext i
      by_cases hi : i < j
      · rw [dite_eq_left hi, ih i hi]
        exact (nativeListOfFn_getD (fun k : Fin j => C.valueAt x k) ⟨i, hi⟩ false).symm
      · rw [dite_eq_right hi]
        symm
        exact List.getD_eq_default _ _ (by simpa only [List.length_ofFn] using Nat.le_of_not_gt hi)

theorem mipreRawGates_eval (C : Circuit) (x : ℕ → Bool) :
    RawClauseGate.evalList (mipreRawGates C) x = C.eval x := by
  unfold RawClauseGate.evalList Circuit.eval
  rw [mipreRawGates_length]
  change (if (C.gates.map mipreRawGate).isEmpty then false else
    RawClauseGate.valueAt (mipreRawGates C) x (C.gates.length - 1)) = _
  cases h : C.gates with
  | nil => simp only [List.map_nil, List.isEmpty_nil, ite_true]
  | cons g gs =>
      simpa only [h, List.map_cons, List.isEmpty_cons, Bool.false_eq_true, ite_false,
        List.cons_ne_nil] using mipreRawGates_valueAt C x (C.gates.length - 1)

end Papers.LowTotalDegree.Tuple
