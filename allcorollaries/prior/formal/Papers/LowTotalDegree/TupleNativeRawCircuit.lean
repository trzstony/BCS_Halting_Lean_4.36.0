module

public import Papers.LowTotalDegree.TupleNativeSuppliedVerifier
public import Papers.LowTotalDegree.TupleSourceClauseFormat
import Mathlib.Tactic

/-! Native lowering of a supplied, guarded and publicly padded raw clause
circuit into the exact metadata used by the arithmetic verifier. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing.MultiTapeTM

/-- Numeric opcode and two source indices. The layout bounds all indices
of a valid descriptor; unrecognized opcodes are false gates. -/
abbrev NativeRawClauseGate := ℕ × (ℕ × ℕ)

def nativeRawClauseGateEncoding : NativeRawClauseGate ↪ List Bool :=
  encPair encUnary (encPair encUnary encUnary)

def nativeRawClauseGateCode : RawClauseGate → NativeRawClauseGate
  | .input i => (0,i,0)
  | .constant false => (1,0,0)
  | .constant true => (2,0,0)
  | .and a b => (3,a,b)
  | .or a b => (4,a,b)
  | .not a => (5,a,0)

def nativeGateTruthRows (f : Bool → Bool → Bool) : List Bool :=
  List.ofFn (fun r => decide (gateBits r 2 = f (gateBits r 0) (gateBits r 1)))

def nativeFalseGate (n j : ℕ) : NativeIdentityGate :=
  ([0,0,n+j],nativeGateTruthRows (fun _ _ => false))

/-- The gate record includes the original target wire even when an invalid
reference was replaced by the constant-false guard. -/
def nativeLowerRawGate (p : (ℕ × ℕ) × NativeRawClauseGate) : NativeIdentityGate :=
  let n := p.1.1
  let j := p.1.2
  let a := p.2.2.1
  let b := p.2.2.2
  let out := n+j
  let op := p.2.1
  if op = 0 then
    if a < n then ([a,0,out],nativeGateTruthRows (fun x _ => x)) else nativeFalseGate n j
  else if op = 2 then ([0,0,out],nativeGateTruthRows (fun _ _ => true))
  else if op = 3 then
    if a < j ∧ b < j then ([n+a,n+b,out],nativeGateTruthRows (· && ·)) else nativeFalseGate n j
  else if op = 4 then
    if a < j ∧ b < j then ([n+a,n+b,out],nativeGateTruthRows (· || ·)) else nativeFalseGate n j
  else if op = 5 then
    if a < j then ([n+a,0,out],nativeGateTruthRows (fun x _ => !x)) else nativeFalseGate n j
  else nativeFalseGate n j

theorem nativeLowerRawGate_polytime :
    ComputableInPolyTime nativeLowerRawGate
      (encPair nativeEnumerationEncoding nativeRawClauseGateEncoding)
      nativeIdentityGateEncoding := by
  unfold nativeLowerRawGate nativeFalseGate nativeEnumerationEncoding nativeRawClauseGateEncoding
    nativeIdentityGateEncoding
  dsimp only
  fun_prop

abbrev NativeRawCircuitInput := ((ℕ × ℕ) × List ℕ) × List NativeRawClauseGate

def nativeRawCircuitEncoding : NativeRawCircuitInput ↪ List Bool :=
  encPair (encPair nativeEnumerationEncoding (encList encUnary))
    (encList nativeRawClauseGateEncoding)

/-- (Primary inputs, padded gate count), literal indices, and the ordered
gate codes. The original last gate remains designated after padding. -/
def nativeLowerRawCircuit (p : NativeRawCircuitInput) : NativeIdentityCircuit :=
  let n := p.1.1.1
  let s := p.1.1.2
  let len := p.2.length
  let out := if 0 < len ∧ len ≤ s then len - 1 else 0
  ((n + out,p.1.2),(List.range s).map (fun j =>
    nativeLowerRawGate ((n,j),p.2.getD j (nativeRawClauseGateCode (.constant false)))))

theorem nativeLowerRawCircuit_polytime :
    ComputableInPolyTime nativeLowerRawCircuit nativeRawCircuitEncoding
      nativeIdentityCircuitEncoding := by
  have hout : ComputableInPolyTime
      (fun p : NativeRawCircuitInput => p.1.1.1 +
        (if 0 < p.2.length ∧ p.2.length ≤ p.1.1.2 then p.2.length - 1 else 0))
      nativeRawCircuitEncoding encUnary := by
    unfold nativeRawCircuitEncoding nativeEnumerationEncoding
    fun_prop
  have hlit : ComputableInPolyTime (fun p : NativeRawCircuitInput => p.1.2)
      nativeRawCircuitEncoding (encList encUnary) := by unfold nativeRawCircuitEncoding; fun_prop
  have hr : ComputableInPolyTime (fun p : NativeRawCircuitInput => List.range p.1.1.2)
      nativeRawCircuitEncoding (encList encUnary) := by
    unfold nativeRawCircuitEncoding nativeEnumerationEncoding
    fun_prop
  have harg : ComputableInPolyTime (fun p : NativeRawCircuitInput × ℕ =>
      ((p.1.1.1.1,p.2),p.1.2.getD p.2 (nativeRawClauseGateCode (.constant false))))
      (encPair nativeRawCircuitEncoding encUnary)
      (encPair nativeEnumerationEncoding nativeRawClauseGateEncoding) := by
    unfold nativeRawCircuitEncoding nativeEnumerationEncoding
    fun_prop
  have hgate := nativeLowerRawGate_polytime.comp harg
  have hlist := ComputableInPolyTime.mapWithInput
    (f := fun (p : NativeRawCircuitInput) j => nativeLowerRawGate ((p.1.1.1,j),
      p.2.getD j (nativeRawClauseGateCode (.constant false)))) hr hgate
  exact (hout.prod hlit).prod hlist

variable {m : Fin 5 → ℕ} {s : ℕ}

local notation "N" => clauseInputCount m
local notation "L" => canonicalFiveLayout m s

private def nativeGuardedGate (hn : 0 < N) (j : Fin s) (g : RawClauseGate) :
    NativeIdentityGate :=
  let q := (g.guarded N j.val).checkedInputs
    (OrderedCircuit.inputWire s ⟨0,hn⟩) (OrderedCircuit.inputWire s)
    (OrderedCircuit.valueWire N ∘ OrderedCircuit.earlier j)
  let wires : Fin 3 → Fin (N+s) :=
    Fin.cases q.1 (Fin.cases q.2.1 (fun _ => OrderedCircuit.valueWire N j))
  (List.ofFn (fun i => (wires i).val),nativeGateTruthRows q.2.2)

private theorem nativeLowerRawGate_guarded (hn : 0 < N) (j : Fin s) (g : RawClauseGate) :
    nativeLowerRawGate ((N,j.val),nativeRawClauseGateCode g) = nativeGuardedGate hn j g := by
  unfold nativeGuardedGate
  cases g with
  | input i =>
    by_cases hi : i < N <;>
      simp [nativeLowerRawGate,nativeRawClauseGateCode,RawClauseGate.guarded,
        OrderedGate.checkedInputs,hi,nativeGateTruthRows,nativeFalseGate,List.ofFn_succ,gateBits]
  | constant b =>
    cases b <;>
      simp [nativeLowerRawGate,nativeRawClauseGateCode,RawClauseGate.guarded,
        OrderedGate.checkedInputs,nativeGateTruthRows,nativeFalseGate,List.ofFn_succ,gateBits]
  | and a b =>
    by_cases hg : a < j.val ∧ b < j.val <;>
      simp [nativeLowerRawGate,nativeRawClauseGateCode,RawClauseGate.guarded,
        OrderedGate.checkedInputs,hg,nativeGateTruthRows,nativeFalseGate,List.ofFn_succ,gateBits,
        OrderedCircuit.earlier]
  | or a b =>
    by_cases hg : a < j.val ∧ b < j.val <;>
      simp [nativeLowerRawGate,nativeRawClauseGateCode,RawClauseGate.guarded,
        OrderedGate.checkedInputs,hg,nativeGateTruthRows,nativeFalseGate,List.ofFn_succ,gateBits,
        OrderedCircuit.earlier]
  | not a =>
    by_cases hg : a < j.val <;>
      simp [nativeLowerRawGate,nativeRawClauseGateCode,RawClauseGate.guarded,
        OrderedGate.checkedInputs,hg,nativeGateTruthRows,nativeFalseGate,List.ofFn_succ,gateBits,
        OrderedCircuit.earlier]

theorem nativeLowerRawGate_typed (gs : List RawClauseGate) (hs : 0 < s)
    (hn : 0 < N) (j : Fin s) :
    nativeLowerRawGate ((N,j.val),nativeRawClauseGateCode (gs.getD j.val (.constant false))) =
      nativeTypedIdentityGate (m := m) (s := s)
        ((RawClauseGate.compile gs N s hs).toCheck hn) j :=
  nativeLowerRawGate_guarded hn j (gs.getD j.val (.constant false))

private theorem nativeRawClauseGateCode_getD (gs : List RawClauseGate) (j : ℕ) :
    (gs.map nativeRawClauseGateCode).getD j (nativeRawClauseGateCode (.constant false)) =
      nativeRawClauseGateCode (gs.getD j (.constant false)) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases gs[j]? <;> rfl

theorem nativeLowerRawCircuit_typed (gs : List RawClauseGate) (hs : 0 < s) (hn : 0 < N) :
    nativeLowerRawCircuit (((N,s),List.ofFn (fun i => ((L).literal i).val)),
      gs.map nativeRawClauseGateCode) =
      nativeTypedIdentityCircuit (m := m) (s := s)
        ((RawClauseGate.compile gs N s hs).toCheck hn) := by
  unfold nativeLowerRawCircuit nativeTypedIdentityCircuit
  simp only [List.length_map]
  congr 1
  · change (N + (if 0 < gs.length ∧ gs.length ≤ s then gs.length - 1 else 0),_) =
      (N + (if _ : 0 < gs.length ∧ gs.length ≤ s then
        (⟨gs.length - 1, by omega⟩ : Fin s) else ⟨0,hs⟩).val,_)
    split <;> rfl
  · apply List.ext_getElem (by simp)
    intro j hj hj'
    have hj₀ : j < s := by simpa using hj
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn,
      nativeRawClauseGateCode_getD]
    exact nativeLowerRawGate_typed gs hs hn ⟨j,hj₀⟩

end Papers.LowTotalDegree.Tuple
