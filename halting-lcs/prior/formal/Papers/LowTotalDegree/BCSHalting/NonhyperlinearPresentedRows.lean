module

public import Papers.LowTotalDegree.BCSHalting.NonhyperlinearWireGroup
import Mathlib.Tactic

/-! The exact ternary row identities inside the finite solution presentation.
The marked element is the same J used by the verified self-code. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.NonhyperlinearPresentedRows

open NonhyperlinearWireGroup NumericWireCode VerifierWireFormat
open NonhyperlinearDiagonal (relators)

def value (L : List RowCode) (x : Letter) : SolutionGroup L :=
  PresentedGroup.of (restrictGen L x)

theorem marked_value (L : List RowCode) : marked L = value L none := rfl

private theorem relator_identity (L : List RowCode) (w : W) (hw : w ∈ words L) :
    FreeGroup.lift (value L) (FreeGroup.mk w) = 1 := by
  let f := (PresentedGroup.mk (relators (finiteWords L))).comp (FreeGroup.map (restrictGen L))
  have hf : FreeGroup.lift (value L) = f := by
    ext g
    simp [f, value, PresentedGroup.of]
  rw [hf]
  change PresentedGroup.mk (relators (finiteWords L))
    (FreeGroup.map (restrictGen L) (FreeGroup.mk w)) = 1
  rw [FreeGroup.map.mk]
  exact PresentedGroup.one_of_mem ⟨rename (restrictGen L) w, List.mem_map_of_mem hw, rfl⟩

private theorem in_words {L : List RowCode} {r : RowCode} (hr : r ∈ L) {w : W}
    (hw : w ∈ rowRelators r) : w ∈ words L :=
  List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r, hr, hw⟩)

private theorem square_identity {L : List RowCode} {x : Letter} (h : square x ∈ words L) :
    value L x * value L x = 1 := by
  simpa [square, FreeGroup.lift_mk] using relator_identity L (square x) h

theorem marked_square (L : List RowCode) : marked L * marked L = 1 :=
  square_identity (List.mem_cons_self)

theorem variable_square {L : List RowCode} {r : RowCode} (hr : r ∈ L)
    {x : Letter} (hv : x ∈ rowVars r) : value L x * value L x = 1 := by
  apply square_identity (in_words hr ?_)
  apply List.mem_append_left
  exact List.mem_append_right _ (List.mem_map_of_mem hv)

private theorem comm_identity {L : List RowCode} {x y : Letter}
    (h : NonhyperlinearWireGroup.commutator x y ∈ words L) :
    Commute (value L x) (value L y) := by
  have he : ((value L x * value L y) * (value L x)⁻¹) * (value L y)⁻¹ = 1 := by
    simpa [NonhyperlinearWireGroup.commutator, FreeGroup.lift_mk, mul_assoc] using
      relator_identity L _ h
  have h₁ := mul_inv_eq_iff_eq_mul.mp he
  have h₂ := mul_inv_eq_iff_eq_mul.mp h₁
  change value L x * value L y = value L y * value L x
  simpa only [one_mul] using h₂

theorem marked_commute_row {L : List RowCode} {r : RowCode} (hr : r ∈ L)
    {x : Letter} (hx : x ∈ rowVars r) : Commute (marked L) (value L x) := by
  apply comm_identity (in_words hr ?_)
  exact List.mem_append_right _ (List.mem_map_of_mem hx)

def rowValue (L : List RowCode) (r : RowCode) (i : Fin 3) : SolutionGroup L :=
  value L (some ((realize r).atSlot i))

theorem rowValue_square {L : List RowCode} {r : RowCode} (hr : r ∈ L) (i : Fin 3) :
    rowValue L r i * rowValue L r i = 1 := by
  apply variable_square hr
  fin_cases i <;> simp [NumericWireCode.realize, WireRow.atSlot, rowVars]

theorem marked_commute_slot {L : List RowCode} {r : RowCode} (hr : r ∈ L) (i : Fin 3) :
    Commute (marked L) (rowValue L r i) := by
  apply marked_commute_row hr
  fin_cases i <;> simp [NumericWireCode.realize, WireRow.atSlot, rowVars]

private theorem row_pair01 {L : List RowCode} {r : RowCode} (hr : r ∈ L) :
    Commute (rowValue L r 0) (rowValue L r 1) := by
  apply comm_identity (in_words hr ?_)
  change NonhyperlinearWireGroup.commutator (some r.1) (some r.2.1) ∈ rowRelators r
  simp [rowRelators, rowCommutators]

private theorem row_pair02 {L : List RowCode} {r : RowCode} (hr : r ∈ L) :
    Commute (rowValue L r 0) (rowValue L r 2) := by
  apply comm_identity (in_words hr ?_)
  change NonhyperlinearWireGroup.commutator (some r.1) (some r.2.2.1) ∈ rowRelators r
  simp [rowRelators, rowCommutators]

private theorem row_pair12 {L : List RowCode} {r : RowCode} (hr : r ∈ L) :
    Commute (rowValue L r 1) (rowValue L r 2) := by
  apply comm_identity (in_words hr ?_)
  change NonhyperlinearWireGroup.commutator (some r.2.1) (some r.2.2.1) ∈ rowRelators r
  simp [rowRelators, rowCommutators]

theorem rowValue_commute {L : List RowCode} {r : RowCode} (hr : r ∈ L) (i j : Fin 3) :
    Commute (rowValue L r i) (rowValue L r j) := by
  fin_cases i <;> fin_cases j
  exacts [Commute.refl _, row_pair01 hr, row_pair02 hr, (row_pair01 hr).symm,
    Commute.refl _, row_pair12 hr, (row_pair02 hr).symm, (row_pair12 hr).symm, Commute.refl _]

theorem rowValue_prod {L : List RowCode} {r : RowCode} (hr : r ∈ L) :
    rowValue L r 0 * (rowValue L r 1 * rowValue L r 2) =
      if r.2.2.2.1 then marked L else 1 := by
  have h := relator_identity L (rowProduct r) (in_words hr (by simp [rowRelators]))
  change value L (some r.1) * (value L (some r.2.1) * value L (some r.2.2.1)) = _
  cases hb : r.2.2.2.1
  · simpa [rowProduct, rowVars, hb, FreeGroup.lift_mk] using h
  · have he : (value L (some r.1) * (value L (some r.2.1) * value L (some r.2.2.1))) *
        marked L = 1 := by
      simpa [rowProduct, rowVars, hb, J, FreeGroup.lift_mk, mul_assoc, marked_value] using h
    simpa only [hb, ↓reduceIte, mul_assoc, marked_square, mul_one, one_mul] using
      congrArg (· * marked L) he

end Papers.LowTotalDegree.BCSHalting.NonhyperlinearPresentedRows
