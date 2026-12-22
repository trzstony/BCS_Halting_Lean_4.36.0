import ExplicitCompiler

/-! Executable normalization of the variable order inside an explicit base
row. No occurrence is deleted, coalesced, or moved. The support is the
same, so the underlying incidence game retains its original row names. -/

namespace HaltingLCS.SortedBaseRows

open ExplicitCompiler

def sortRow (r : BaseRow) : BaseRow :=
  if r.a ≤ r.b then
    if r.b ≤ r.c then r
    else if r.a ≤ r.c then ⟨r.a, r.c, r.b, r.rhs⟩
    else ⟨r.c, r.a, r.b, r.rhs⟩
  else if r.a ≤ r.c then ⟨r.b, r.a, r.c, r.rhs⟩
  else if r.b ≤ r.c then ⟨r.b, r.c, r.a, r.rhs⟩
  else ⟨r.c, r.b, r.a, r.rhs⟩

def mentions (r : BaseRow) (v : Nat) : Prop := v = r.a ∨ v = r.b ∨ v = r.c

theorem sortRow_mentions (r : BaseRow) (v : Nat) :
    mentions (sortRow r) v ↔ mentions r v := by
  unfold sortRow
  split <;> split <;> (try split) <;> simp [mentions, or_left_comm, or_comm]

theorem sortRow_rhs (r : BaseRow) : (sortRow r).rhs = r.rhs := by
  unfold sortRow
  split <;> split <;> (try split) <;> rfl

theorem sortRow_strict (r : BaseRow) (hr : r.Distinct) :
    (sortRow r).a < (sortRow r).b ∧ (sortRow r).b < (sortRow r).c := by
  obtain ⟨hab, hac, hbc⟩ := hr
  unfold sortRow
  split <;> split <;> (try split) <;> (try dsimp) <;> omega

def sortAll (rows : Array BaseRow) : Array BaseRow := rows.map sortRow

theorem sortAll_size (rows : Array BaseRow) : (sortAll rows).size = rows.size := by
  simp [sortAll]

theorem sortAll_at (rows : Array BaseRow) (i : Nat) (hi : i < rows.size) :
    (sortAll rows)[i]'(by simpa [sortAll_size] using hi) = sortRow rows[i] := by
  simp [sortAll]

/-- Legacy affine-data convention and literal final row emitter combined. -/
def orderedEmit (rows : Array BaseRow) (k : Nat) : List FinalRow :=
  emit (sortAll rows) k

theorem orderedEmit_length (rows : Array BaseRow) (k : Nat) :
    (orderedEmit rows k).length = (24 * rows.size) ^ k := by
  simp only [orderedEmit, emit_length, sortAll_size]

end HaltingLCS.SortedBaseRows

#print axioms HaltingLCS.SortedBaseRows.sortRow_mentions
#print axioms HaltingLCS.SortedBaseRows.sortRow_rhs
#print axioms HaltingLCS.SortedBaseRows.sortRow_strict
#print axioms HaltingLCS.SortedBaseRows.sortAll_at
#print axioms HaltingLCS.SortedBaseRows.orderedEmit_length
