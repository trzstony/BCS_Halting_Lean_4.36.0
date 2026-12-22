import HardwiredInput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-! Framed binary record emission for the input-dependent normalization table.
The source program and its alphabet can be fixed; only the input word varies. -/

namespace HaltingLCS.NormalizationWirePolyTime

open Turing Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.MarkedReturn HaltingLCS.HardwiredInput

abbrev Address := ℕ × ℕ
abbrev SymbolCode := Bool × ℕ × ℕ
abbrev Row := Address × SymbolCode × ℕ × Address × SymbolCode

local notation "encAddress" => encPair encNat encNat
local notation "encSymbol" => encPair encBool (encPair encNat encNat)
local notation "encRow" =>
  encPair encAddress (encPair encSymbol (encPair encNat (encPair encAddress encSymbol)))

def writeRow (v i : ℕ) (a : SymbolCode) : Row :=
  ((0, i), a, 3, (1, i), (a.1, v, a.2.2))

def moveRow (i : ℕ) (a : SymbolCode) : Row :=
  ((1, i), a, 2, (0, i + 1), (false, 0, 0))

def stopWriteRow (i : ℕ) (a : SymbolCode) : Row :=
  ((0, i), a, 3, (4, 0), a)

def stopMoveRow (i : ℕ) (a : SymbolCode) : Row :=
  ((1, i), a, 3, (4, 0), a)

def writerRows (alphabet : List SymbolCode) (input : List ℕ) : List Row :=
  input.zipIdx.flatMap fun (v,i) => alphabet.flatMap fun a => [writeRow v i a, moveRow i a]

def stopRows (alphabet : List SymbolCode) (n : ℕ) : List Row :=
  alphabet.flatMap fun a => [stopWriteRow n a, stopMoveRow n a]

def wire (alphabet : List SymbolCode) (fixedRows : List Row) (input : List ℕ) : List Row :=
  writerRows alphabet input ++ stopRows alphabet input.length ++ fixedRows

theorem writerRows_polytime (alphabet : List SymbolCode) :
    ComputableInPolyTime (writerRows alphabet) (encList encNat) (encList encRow) := by
  unfold writerRows
  refine flatMapWithInput (zipIdx encNat) ?_
  let encIn := encPair (encList encNat) (encPair encNat encUnary)
  have hv : ComputableInPolyTime (fun p : List ℕ × (ℕ × ℕ) => p.2.1) encIn encNat :=
    (snd (encList encNat) (encPair encNat encUnary)).fst'
  have hi : ComputableInPolyTime (fun p : List ℕ × (ℕ × ℕ) => p.2.2) encIn encNat :=
    unary_to_binary.comp ((snd (encList encNat) (encPair encNat encUnary)).snd')
  have hin : ComputableInPolyTime (fun p : List ℕ × (ℕ × ℕ) => p.2.2 + 1) encIn encNat :=
    binary_add' hi (const 1)
  apply flatMapConst alphabet
  intro a _
  have hwrite : ComputableInPolyTime (fun p : List ℕ × (ℕ × ℕ) => writeRow p.2.1 p.2.2 a)
      encIn encRow :=
    ((const 0).prod hi).prod ((const a).prod ((const 3).prod
      (((const 1).prod hi).prod ((const a.1).prod (hv.prod (const a.2.2))))))
  have hmove : ComputableInPolyTime (fun p : List ℕ × (ℕ × ℕ) => moveRow p.2.2 a)
      encIn encRow :=
    ((const 1).prod hi).prod ((const a).prod ((const 2).prod
      (((const 0).prod hin).prod (const (false, 0, 0)))))
  exact hwrite.cons' (hmove.cons' (const []))

theorem stopRows_polytime (alphabet : List SymbolCode) :
    ComputableInPolyTime (stopRows alphabet) encUnary (encList encRow) := by
  unfold stopRows
  apply flatMapConst alphabet
  intro a _
  have hwrite : ComputableInPolyTime (fun i => stopWriteRow i a) encUnary encRow :=
    ((const 0).prod unary_to_binary).prod ((const a).prod ((const 3).prod (const ((4, 0), a))))
  have hmove : ComputableInPolyTime (fun i => stopMoveRow i a) encUnary encRow :=
    ((const 1).prod unary_to_binary).prod ((const a).prod ((const 3).prod (const ((4, 0), a))))
  exact hwrite.cons' (hmove.cons' (const []))

/-- This is an actual Turing encoding polynomial-time certificate, in the
standard framed output encoding with binary indices. Each fixed program
can supply its constant part and its finite read alphabet. -/
theorem wire_polytime (alphabet : List SymbolCode) (fixedRows : List Row) :
    ComputableInPolyTime (wire alphabet fixedRows) (encList encNat) (encList encRow) :=
  listAppend' (listAppend' (writerRows_polytime alphabet)
    ((stopRows_polytime alphabet).comp (length_list encNat))) (const fixedRows)

section WireSemantics

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

def stateCode {n nq : ℕ} (eq : Λ ≃ Fin nq) : Control n Λ → Address
  | .inl (i, false) => (0, i.val)
  | .inl (i, true) => (1, i.val)
  | .inr (.inl (false, q)) => (2, (eq q).val)
  | .inr (.inl (true, q)) => (3, (eq q).val)
  | .inr (.inr i) => (4 + i.val, 0)

omit [Inhabited Λ] in
@[simp]
theorem stateCode_simulate {n nq : ℕ} (eq : Λ ≃ Fin nq) (neg : Bool) (q : Λ) :
    stateCode eq (simulate (n := n) neg q) = (if neg then 3 else 2, (eq q).val) := by
  cases neg <;> rfl


omit [Inhabited Λ] in
@[simp]
theorem stateCode_rewind {n nq : ℕ} (eq : Λ ≃ Fin nq) :
    stateCode eq (rewind (n := n)) = (4, 0) := rfl

omit [Inhabited Λ] in
@[simp]
theorem stateCode_returning {n nq : ℕ} (eq : Λ ≃ Fin nq) :
    stateCode eq (returning (n := n)) = (5, 0) := rfl

omit [Inhabited Λ] in
@[simp]
theorem stateCode_accept {n nq : ℕ} (eq : Λ ≃ Fin nq) :
    stateCode eq (accept (n := n)) = (6, 0) := rfl


def symbolCode {ns : ℕ} (es : Γ ≃ Fin ns) (a : Symbol Γ) : SymbolCode :=
  (a.1, (es a.2.1).val, (es a.2.2).val)

def rowOf {nq ns : ℕ} (M : TM0.Machine Γ Λ) (input : List Γ)
    (eq : Λ ≃ Fin nq) (es : Γ ≃ Fin ns) (q : Control input.length Λ) (a : Symbol Γ) : Row :=
  let head := stateCode eq q
  let read := symbolCode es a
  match normalize M input q a with
  | none => (head, read, 0, (0, 0), (false, 0, 0))
  | some (p, .move .left) => (head, read, 1, stateCode eq p, (false, 0, 0))
  | some (p, .move .right) => (head, read, 2, stateCode eq p, (false, 0, 0))
  | some (p, .write b) => (head, read, 3, stateCode eq p, symbolCode es b)

theorem writeRow_eq {nq ns : ℕ} (M : TM0.Machine Γ Λ) (input : List Γ)
    (eq : Λ ≃ Fin nq) (es : Γ ≃ Fin ns) (i : Fin (input.length + 1))
    (hi : i.val < input.length) (a : Symbol Γ) :
    rowOf M input eq es (writeInput i) a =
      writeRow (es (input.getD i.val default)).val i.val (symbolCode es a) := by
  rw [rowOf, write_rule M input i hi]
  rfl

theorem moveRow_eq {nq ns : ℕ} (M : TM0.Machine Γ Λ) (input : List Γ)
    (eq : Λ ≃ Fin nq) (es : Γ ≃ Fin ns) (i : Fin (input.length + 1))
    (hi : i.val < input.length) (a : Symbol Γ) :
    rowOf M input eq es (moveInput i) a = moveRow i.val (symbolCode es a) := by
  rw [rowOf, move_rule M input i hi]
  rfl

theorem stopRows_eq {nq ns : ℕ} (M : TM0.Machine Γ Λ) (input : List Γ)
    (eq : Λ ≃ Fin nq) (es : Γ ≃ Fin ns) (a : Symbol Γ) :
    rowOf M input eq es (writeInput (Fin.last input.length)) a =
        stopWriteRow input.length (symbolCode es a) ∧
      rowOf M input eq es (moveInput (Fin.last input.length)) a =
        stopMoveRow input.length (symbolCode es a) := by
  constructor
  · rw [rowOf, prefix_end_rule]
    rfl
  · have h : normalize M input (moveInput (Fin.last input.length)) a = some (rewind, .write a) := by
      simp [HardwiredInput.normalize, moveInput]
    rw [rowOf, h]
    rfl


/-- All read symbols and all controller states that do not depend on the input
cursor. A fixed source program makes the second part of the table constant. -/
def physicalAlphabet {ns : ℕ} (es : Γ ≃ Fin ns) : List (Symbol Γ) :=
  [false, true].flatMap fun b => (List.finRange ns).flatMap fun u =>
    (List.finRange ns).map fun v => (b, es.symm u, es.symm v)

def stableStates {nq : ℕ} (eq : Λ ≃ Fin nq) : List ((Bool × Λ) ⊕ Fin 3) :=
  (List.finRange nq).flatMap (fun q => [.inl (false, eq.symm q), .inl (true, eq.symm q)]) ++
    (List.finRange 3).map Sum.inr

theorem stableRow_eq {nq ns : ℕ} (M : TM0.Machine Γ Λ) (input : List Γ)
    (eq : Λ ≃ Fin nq) (es : Γ ≃ Fin ns) (q : (Bool × Λ) ⊕ Fin 3) (a : Symbol Γ) :
    rowOf M input eq es (.inr q) a = rowOf M [] eq es (.inr q) a := by
  rcases q with ⟨neg, q⟩ | phase
  · change rowOf M input eq es (simulate neg q) a = rowOf M [] eq es (simulate neg q) a
    simp only [rowOf, simulation_rule, HaltingLCS.FoldMachine.action]
    cases hm : M q (HaltingLCS.FoldMachine.track neg a) with
    | none => simp
    | some b =>
      obtain ⟨q', b⟩ := b
      cases b with
      | write v => simp
      | move d =>
        rcases hA : (HaltingLCS.FoldMachine.foldMove neg d a.1).2 with (_ | d')
        · simp only [hA, HaltingLCS.FoldMachine.motionStmt, stateCode_simulate]
        · cases d' <;> simp only [hA, HaltingLCS.FoldMachine.motionStmt, stateCode_simulate]
  · fin_cases phase
    · change rowOf M input eq es rewind a = rowOf M [] eq es rewind a
      simp only [rowOf, rewind_rule, sweep]
      by_cases ha : a.1 = true <;> simp [ha]
    · change rowOf M input eq es returning a = rowOf M [] eq es returning a
      simp only [rowOf, return_rule, sweep]
      by_cases ha : a.1 = true <;> simp [ha]
    · change rowOf M input eq es accept a = rowOf M [] eq es accept a
      rfl

def stableRows {nq ns : ℕ} (M : TM0.Machine Γ Λ) (input : List Γ)
    (eq : Λ ≃ Fin nq) (es : Γ ≃ Fin ns) : List Row :=
  (stableStates eq).flatMap fun q => (physicalAlphabet es).map (rowOf M input eq es (.inr q))

theorem stableRows_eq {nq ns : ℕ} (M : TM0.Machine Γ Λ) (input : List Γ)
    (eq : Λ ≃ Fin nq) (es : Γ ≃ Fin ns) :
    stableRows M input eq es = stableRows M [] eq es := by
  unfold stableRows
  apply List.flatMap_congr
  intro q _
  exact List.map_congr_left (fun a _ => stableRow_eq M input eq es q a)

/-- The exact table read directly from the transition function, using explicit
tags and read-alphabet order independent of program running time. -/
def actualTable {nq ns : ℕ} (M : TM0.Machine Γ Λ) (input : List Γ)
    (eq : Λ ≃ Fin nq) (es : Γ ≃ Fin ns) : List Row :=
  (input.zipIdx.flatMap fun (_v, i) =>
    if hi : i < input.length then
      (physicalAlphabet es).flatMap fun a =>
        [rowOf M input eq es (writeInput ⟨i, by omega⟩) a,
          rowOf M input eq es (moveInput ⟨i, by omega⟩) a]
    else []) ++
  ((physicalAlphabet es).flatMap fun a =>
    [rowOf M input eq es (writeInput (Fin.last input.length)) a,
      rowOf M input eq es (moveInput (Fin.last input.length)) a]) ++
  stableRows M input eq es

def fixedSourceWire {nq ns : ℕ} (M : TM0.Machine Γ Λ) (eq : Λ ≃ Fin nq) (es : Γ ≃ Fin ns) :
    List ℕ → List Row :=
  wire ((physicalAlphabet es).map (symbolCode es)) (stableRows M [] eq es)

theorem fixedSourceWire_polytime {nq ns : ℕ} (M : TM0.Machine Γ Λ)
    (eq : Λ ≃ Fin nq) (es : Γ ≃ Fin ns) :
    ComputableInPolyTime (fixedSourceWire M eq es) (encList encNat) (encList encRow) :=
  wire_polytime _ _

theorem fixedSourceWire_eq_actualTable {nq ns : ℕ} (M : TM0.Machine Γ Λ) (input : List Γ)
    (eq : Λ ≃ Fin nq) (es : Γ ≃ Fin ns) :
    fixedSourceWire M eq es (input.map fun a => (es a).val) = actualTable M input eq es := by
  simp only [fixedSourceWire, wire, actualTable, List.length_map]
  rw [stableRows_eq M input eq es]
  congr 1
  · congr 1
    · unfold writerRows
      rw [List.zipIdx_map, List.flatMap_map]
      apply List.flatMap_congr
      rintro ⟨v, i⟩ hp
      obtain ⟨hi, hv⟩ := List.mem_zipIdx' hp
      rw [dite_eq_left hi]
      change ((physicalAlphabet es).map (symbolCode es)).flatMap
        (fun a => [writeRow (es v).val i a, moveRow i a]) = _
      rw [List.flatMap_map]
      apply List.flatMap_congr
      intro a _
      rw [writeRow_eq M input eq es _ hi, moveRow_eq M input eq es _ hi,
        List.getD_eq_getElem _ _ hi, hv]
    · rw [stopRows, List.flatMap_map]
      apply List.flatMap_congr
      intro a _
      obtain ⟨hw, hm⟩ := stopRows_eq M input eq es a
      rw [hw, hm]

end WireSemantics
end HaltingLCS.NormalizationWirePolyTime

#print axioms HaltingLCS.NormalizationWirePolyTime.wire_polytime
#print axioms HaltingLCS.NormalizationWirePolyTime.writeRow_eq
#print axioms HaltingLCS.NormalizationWirePolyTime.moveRow_eq
#print axioms HaltingLCS.NormalizationWirePolyTime.stopRows_eq

#print axioms HaltingLCS.NormalizationWirePolyTime.fixedSourceWire_polytime
#print axioms HaltingLCS.NormalizationWirePolyTime.fixedSourceWire_eq_actualTable
