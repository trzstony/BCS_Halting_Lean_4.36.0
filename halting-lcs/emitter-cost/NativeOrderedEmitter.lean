import NativeRowEmitter
import SortedBaseRows
import Mathlib.Tactic

/-! Sorting the three names inside each row and composing the machine
certificates for ceiling expansion and final emission. -/

namespace HaltingLCS.NativeOrderedEmitter

open Turing.MultiTapeTM ComputableInPolyTime
open ExplicitCompiler NativeEmitterPrimitives NativeRowSyntax NativeRowEmitter SortedBaseRows

def sortWord (r : BaseWord) : BaseWord :=
  let (a, b, c, rhs) := r
  if a ≤ b then
    if b ≤ c then r
    else if a ≤ c then (a, c, b, rhs)
    else (c, a, b, rhs)
  else if a ≤ c then (b, a, c, rhs)
  else if b ≤ c then (b, c, a, rhs)
  else (c, b, a, rhs)

theorem sortWord_exact (r : BaseWord) : decodeBase (sortWord r) = sortRow (decodeBase r) := by
  rcases r with ⟨a, b, c, rhs⟩
  by_cases hab : a ≤ b <;> by_cases hbc : b ≤ c <;> by_cases hac : a ≤ c <;>
    simp [sortWord, sortRow, decodeBase, hab, hbc, hac]

private theorem binary_le_cost {α : Type} {enc : α ↪ List Bool} {a b : α → ℕ}
    (ha : ComputableInPolyTime a enc encNat) (hb : ComputableInPolyTime b enc encNat) :
    ComputableInPolyTime (fun r => decide (a r ≤ b r)) enc encBool := by
  simpa only [Function.comp_def, ← decide_not, not_lt] using bool_not.comp (binary_lt' hb ha)

theorem sortWord_polytime :
    ComputableInPolyTime sortWord rowEncoding rowEncoding := by
  have ha := fst encNat (encPair encNat (encPair encNat encBool))
  have hrest := snd encNat (encPair encNat (encPair encNat encBool))
  have hb := (fst encNat (encPair encNat encBool)).comp hrest
  have ht := (snd encNat (encPair encNat encBool)).comp hrest
  have hc := (fst encNat encBool).comp ht
  have he := (snd encNat encBool).comp ht
  have hab := binary_le_cost ha hb
  have hbc := binary_le_cost hb hc
  have hac := binary_le_cost ha hc
  have idRow : ComputableInPolyTime (fun r : BaseWord => r) rowEncoding rowEncoding := id'
  have acb := ha.prod (hc.prod (hb.prod he))
  have cab := hc.prod (ha.prod (hb.prod he))
  have bac := hb.prod (ha.prod (hc.prod he))
  have bca := hb.prod (hc.prod (ha.prod he))
  have cba := hc.prod (hb.prod (ha.prod he))
  change ComputableInPolyTime (fun r : BaseWord =>
    if r.1 ≤ r.2.1 then
      if r.2.1 ≤ r.2.2.1 then r
      else if r.1 ≤ r.2.2.1 then (r.1, r.2.2.1, r.2.1, r.2.2.2)
      else (r.2.2.1, r.1, r.2.1, r.2.2.2)
    else if r.1 ≤ r.2.2.1 then (r.2.1, r.1, r.2.2.1, r.2.2.2)
    else if r.2.1 ≤ r.2.2.1 then (r.2.1, r.2.2.1, r.1, r.2.2.2)
    else (r.2.2.1, r.2.1, r.1, r.2.2.2)) rowEncoding rowEncoding
  simpa only [decide_eq_true_eq, Function.comp_def] using
    hab.ite (hbc.ite idRow (hac.ite acb cab)) (hac.ite bac (hbc.ite bca cba))

def sortTable (rows : Table) : Table := rows.map sortWord

theorem sortTable_polytime : ComputableInPolyTime sortTable tableEncoding tableEncoding := by
  change ComputableInPolyTime (fun rows : Table => rows.map sortWord) tableEncoding tableEncoding
  exact mapWith (sortWord_polytime.comp (snd tableEncoding rowEncoding))
    (id' (encIn := tableEncoding)) id'

theorem baseArray_sortTable (rows : Table) :
    baseArray (sortTable rows) = sortAll (baseArray rows) := by
  simp [baseArray, sortTable, sortAll, List.map_map, Function.comp_def, sortWord_exact]

/-- The exact sorted-name emitter, not merely a different emitter with
the same number of output rows. -/
theorem ordered_explicit_emitter_polytime (k : ℕ) :
    ComputableInPolyTime (fun rows : Table => (orderedEmit (baseArray rows) k).map encodeFinal)
      tableEncoding (encList finalEncoding) := by
  have h := (emitWords_polytime k).comp sortTable_polytime
  have he : emitWords k ∘ sortTable =
      fun rows : Table => (orderedEmit (baseArray rows) k).map encodeFinal := by
    funext rows
    simp [emitWords_exact, orderedEmit, baseArray_sortTable]
  rwa [← he]

abbrev WeightedTable := List (BaseWord × (ℕ × ℕ))
abbrev weightedTableEncoding : WeightedTable ↪ List Bool := WeightedInputEncoding rowEncoding

/-- Capped only on arbitrary malformed inputs; the cap is inert on valid
probability weights. This stage starts with the explicit weighted
width-three base rows, not with the machine program. -/
def orderedWeightedEmit (k : ℕ) (rows : WeightedTable) : List FinalWord :=
  (orderedEmit (baseArray (uniformizeCapped rows)) k).map encodeFinal

theorem orderedWeightedEmit_polytime (k : ℕ) :
    ComputableInPolyTime (orderedWeightedEmit k) weightedTableEncoding (encList finalEncoding) :=
  (ordered_explicit_emitter_polytime k).comp (uniformizeCapped_polytime rowEncoding)

def originalWeightedRows (rows : WeightedTable) : List (BaseRow × Weight) :=
  rows.map fun r => (decodeBase r.1, ⟨r.2.1, r.2.2⟩)

theorem orderedWeightedEmit_exact (k : ℕ) (rows : WeightedTable)
    (hp : ∀ r ∈ rows, 0 < r.2.2 ∧ r.2.1 ≤ r.2.2) :
    orderedWeightedEmit k rows =
      (orderedEmit (uniformize (originalWeightedRows rows)).toArray k).map encodeFinal := by
  unfold orderedWeightedEmit
  rw [uniformizeCapped_eq _ hp]
  have hb : baseArray (uniformize (rows.map fun a => (a.1, ⟨a.2.1, a.2.2⟩))) =
      (uniformize (originalWeightedRows rows)).toArray := by
    simp [baseArray, uniformize, originalWeightedRows, List.map_flatMap, List.flatMap_map,
      List.map_replicate]
  rw [hb]

end HaltingLCS.NativeOrderedEmitter

#print axioms HaltingLCS.NativeOrderedEmitter.ordered_explicit_emitter_polytime
#print axioms HaltingLCS.NativeOrderedEmitter.orderedWeightedEmit_polytime
#print axioms HaltingLCS.NativeOrderedEmitter.orderedWeightedEmit_exact
