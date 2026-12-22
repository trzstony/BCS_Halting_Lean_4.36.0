import NativeKernelCanonicalTable
import NativeKernelShortOrdinals
import NativeActualDenseViewJoin

/-! The nested legal views on the emitted dense numeric names.
All casts below are between the literal width-list index and the
same ordinal in the checked outer kernel table. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000

namespace HaltingLCS.NativeActualNestedShape

open Papers.LowTotalDegree.BCSHalting CVY HaltingLCSCodeView
open HaltingLCS.NativeConcreteKernelSetup
open HaltingLCS.NativeKernelCanonicalTable HaltingLCS.NativeKernelOrderedDraws
open HaltingLCS.NativeRootMassArithmetic (Fraction)
open HaltingLCS.NativeLegalViewPackets (CoefficientView)
open HaltingLCS.NativeKernelNestedViews (widths globalCount auxWidth flattenView renumber)
open HaltingLCS.NativeOrderedViewFidelity (Witness index_bound)
open HaltingLCS.NativeNestedDenseModel (LocalSize innerName)

noncomputable section

attribute [local irreducible] nth indexedViews

variable {n : ℕ} (S : Selected n) (mat : List NativeCoefficientRows.Row) (budget : ℕ)
variable (μs : Fin n → Fraction)
local notation "v" => nth S mat budget μs

def ws : List ℕ := widths (List.ofFn v)

theorem ws_length : (ws S mat budget μs).length = layerCount n := by
  simp only [ws,widths,List.length_map,List.length_ofFn]

def outerIndex (i : Fin (ws S mat budget μs).length) : Fin (layerCount n) :=
  Fin.cast (ws_length S mat budget μs) i

def outerAt (i : Fin (ws S mat budget μs).length) : CoefficientView :=
  v (outerIndex S mat budget μs i)

private theorem get_map_ofFn' {A B : Type} {k : ℕ} (f : Fin k → A) (g : A → B)
    (i : Fin ((List.ofFn f).map g).length) :
    ((List.ofFn f).map g).get i =
      g (f (Fin.cast (by simp only [List.length_map,List.length_ofFn]) i)) := by
  simp only [List.get_eq_getElem,List.getElem_map,List.getElem_ofFn]
  rfl

theorem width_at (i : Fin (ws S mat budget μs).length) :
    (ws S mat budget μs).get i = auxWidth (outerAt S mat budget μs i).2.2.1.length := by
  unfold outerAt outerIndex
  let g : CoefficientView → ℕ := fun x => auxWidth x.2.2.1.length
  exact get_map_ofFn' v g i

theorem outer_bound (i : Fin (ws S mat budget μs).length) (j : ℕ)
    (hj : j ∈ (outerAt S mat budget μs i).2.2.1) : j < globalCount n := by
  unfold outerAt at hj
  exact index_bound (indexedViews S mat)
    (indexedWitness S mat budget μs (outerIndex S mat budget μs i)) j hj

theorem outer_pos (i : Fin (ws S mat budget μs).length) :
    0 < (outerAt S mat budget μs i).2.2.1.length := by
  unfold outerAt
  exact nth_size S mat budget μs (outerIndex S mat budget μs i)

def outerSlots (i : Fin (ws S mat budget μs).length) : List ℕ :=
  (outerAt S mat budget μs i).2.2.1

def outerArity (i : Fin (ws S mat budget μs).length) : ℕ :=
  (outerSlots S mat budget μs i).length

abbrev innerIndex (i : Fin (ws S mat budget μs).length) : Type :=
  Fin (layerCount (outerArity S mat budget μs i))


private def castView {p q : ℕ} {T : Type} (h : p = q) (X : Views p T) :
    Views q T where
  width := X.width
  positive := X.positive
  legal := X.legal
  index t j := Fin.cast h (X.index t j)

private theorem cast_witness {p q : ℕ} {T : Type} (h : p = q) (X : Views p T)
    {t : T} {a : CoefficientView} (H : Witness X t a) : Witness (castView h X) t a :=
  ⟨H.size_eq,H.exactIndex,H.exactRange⟩

variable (S' : ∀ i : Fin (ws S mat budget μs).length, Selected (outerArity S mat budget μs i))

local notation "l" => outerArity S mat budget μs
local notation "T" => innerIndex S mat budget μs
local notation "o" => outerAt S mat budget μs
local notation "slots" => outerSlots S mat budget μs

def innerAt (i : Fin (ws S mat budget μs).length) (t : T i) : CoefficientView :=
  nth (S' i) (NativeNestedKernelInput.innerData (o i)).2.2.1 (o i).1 (fun _ => (1,l i)) t

private theorem innerSize (i : Fin (ws S mat budget μs).length) :
    globalCount (l i) = LocalSize slots i :=
  congrArg (l i + ·) (width_at S mat budget μs i).symm

def innerModel (i : Fin (ws S mat budget μs).length) : Views (LocalSize slots i) (T i) :=
  castView (innerSize S mat budget μs i)
    (indexedViews (S' i) (NativeNestedKernelInput.innerData (o i)).2.2.1)

theorem inner_witness (i : Fin (ws S mat budget μs).length) (t : T i) :
    Witness (innerModel S mat budget μs S' i) t (innerAt S mat budget μs S' i t) :=
  cast_witness (innerSize S mat budget μs i) _
    (indexedWitness (S' i) (NativeNestedKernelInput.innerData (o i)).2.2.1 (o i).1
      (fun _ => (1,l i)) t)

abbrev dense : Views (globalCount n+(ws S mat budget μs).sum) (Σ i, T i) :=
  NativeActualDenseViewJoin.dense o (outer_bound S mat budget μs) (innerModel S mat budget μs S')

theorem dense_witness (i : Fin (ws S mat budget μs).length) (t : T i) (key : ℕ) :
    Witness (dense S mat budget μs S') ⟨i,t⟩
      (renumber (flattenView (((ws S mat budget μs,globalCount n),(i.val,0)),
        (o i,innerAt S mat budget μs S' i t)),key)) :=
  NativeActualDenseViewJoin.renumberWitness
    (NativeActualDenseViewJoin.flattenWitness o (outer_bound S mat budget μs)
      (innerModel S mat budget μs S') i t _ (inner_witness S mat budget μs S' i t) 0) key

end
end HaltingLCS.NativeActualNestedShape

#print axioms HaltingLCS.NativeActualNestedShape.width_at
#print axioms HaltingLCS.NativeActualNestedShape.dense_witness
