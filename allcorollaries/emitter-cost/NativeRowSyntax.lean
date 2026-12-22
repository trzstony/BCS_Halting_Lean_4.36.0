import ExplicitCompiler

/-! A typed tuple encoding of the exact same emitter. It keeps every
row occurrence; only the type of the output variable-name packet changes. -/

namespace HaltingLCS.NativeRowSyntax

open ExplicitCompiler

abbrev BaseWord := Nat × Nat × Nat × Bool
abbrev Table := List BaseWord
abbrev IncWord := List Nat
abbrev NameWord := Nat × List Nat × Nat
abbrev FinalWord := NameWord × NameWord × NameWord × Bool

def decodeBase (r : BaseWord) : BaseRow := ⟨r.1, r.2.1, r.2.2.1, r.2.2.2⟩

def encodeName : Name → NameWord
  | .x x m => (0, x, m)
  | .d x m => (1, x, m)
  | .y y m => (2, y, m)

def encodeFinal (r : FinalRow) : FinalWord := (encodeName r.a, encodeName r.b, encodeName r.c, r.rhs)

def baseArray (rows : Table) : Array BaseRow := (rows.map decodeBase).toArray

def readRow (rows : Table) (i : Nat) : BaseWord := rows.getD (i / 3) default

def readVar (p : Table × Nat) : Nat :=
  let r := readRow p.1 p.2
  let s := p.2 % 3
  if s = 0 then r.1 else if s = 1 then r.2.1 else r.2.2.1

abbrev TransposeInput := IncWord × Nat
abbrev OffsetInput := Table × IncWord × Nat
abbrev CompareInput := Table × IncWord × Nat × Nat

def transposeFixed : Nat → TransposeInput → Nat
  | 0, _ => 0
  | k + 1, (is, s) =>
    (if s.testBit 0 then transposePiece (is.headD 0 % 3) else 0) +
      4 * transposeFixed k (is.tail, s / 2)

def offsetFixed : Nat → OffsetInput → Bool
  | 0, _ => false
  | k + 1, (rows, is, s) =>
    let i := is.headD 0
    Bool.xor (s.testBit 0 && i % 3 == 2 && (readRow rows i).2.2.2)
      (offsetFixed k (rows, is.tail, s / 2))

def comparisonWord (k : Nat) (p : CompareInput) : FinalWord :=
  let inc := p.2.1
  let h := p.2.2.1
  let s := p.2.2.2
  let x := inc.map (· / 3)
  let y := inc.map fun i => readVar (p.1, i)
  ((0, x, h), (1, x, h.xor (transposeFixed k (inc, s))), (2, y, s),
    offsetFixed k (p.1, inc, s))

def emitWords (k : Nat) (rows : Table) : List FinalWord :=
  (tuples (3 * rows.length) k).flatMap fun inc =>
    (List.range (2 ^ (2 * k))).flatMap fun h =>
      (List.range (2 ^ k)).map fun s => comparisonWord k (rows, inc, h, s)

theorem baseArray_size (rows : Table) : (baseArray rows).size = rows.length := by
  simp [baseArray]

theorem baseArray_getD (rows : Table) (i : Nat) :
    (baseArray rows).getD i default = decodeBase (rows.getD i default) := by
  simp only [baseArray, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
    List.getD_eq_getElem?_getD]
  cases h : rows[i]? <;> rfl

theorem readVar_exact (rows : Table) (i : Nat) :
    readVar (rows, i) = boardVar ((baseArray rows).getD (i / 3) default) (i % 3) := by
  rw [baseArray_getD]
  rfl

theorem transposeFixed_exact (inc : IncWord) (s : Nat) :
    transposeFixed inc.length (inc, s) = transposeMask inc s := by
  induction inc generalizing s with
  | nil => rfl
  | cons i is ih =>
    simp [transposeFixed, transposeMask, ih]

theorem offsetFixed_exact (rows : Table) (inc : IncWord) (s : Nat) :
    offsetFixed inc.length (rows, inc, s) = offsetParity (baseArray rows) inc s := by
  induction inc generalizing s with
  | nil => rfl
  | cons i is ih =>
    simp only [List.length_cons, offsetFixed, offsetParity, List.headD_cons, List.tail_cons, readRow, ih]
    rw [baseArray_getD]
    rfl

theorem comparisonWord_exact (rows : Table) (inc : IncWord) (h s : Nat) :
    comparisonWord inc.length (rows, inc, h, s) =
      encodeFinal (comparisonRow (baseArray rows) inc h s) := by
  simp [comparisonWord, encodeFinal, comparisonRow, encodeName,
    transposeFixed_exact, offsetFixed_exact, readVar_exact]

theorem emitWords_exact (k : Nat) (rows : Table) :
    emitWords k rows = (emit (baseArray rows) k).map encodeFinal := by
  unfold emitWords emit
  simp only [baseArray_size, List.map_flatMap, List.map_map]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro inc hi
  have hlen := (mem_tuples_iff.mp hi).1
  apply congrArg List.flatten
  apply List.map_congr_left
  intro h _
  apply List.map_congr_left
  intro s _
  simpa only [hlen, Function.comp_def] using comparisonWord_exact rows inc h s

end HaltingLCS.NativeRowSyntax

#print axioms HaltingLCS.NativeRowSyntax.comparisonWord_exact
#print axioms HaltingLCS.NativeRowSyntax.emitWords_exact
