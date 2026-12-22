import NativeCodeExtrasCorrect

/-! Computable coordinates of every tagged generator in a completed native
code. The original label table specifies the original generators directly;
basis and prefix vectors are recovered from the remaining two tags. -/
set_option autoImplicit false
set_option maxHeartbeats 180000

namespace HaltingLCS.NativeStandaloneCodeLabels

open Papers.LowTotalDegree.BCSHalting HaltingLCSCodeNamedPresentation
open NativeCodeExtras (Input Gen genOf labels rowAt)
open NativeBinarySelection (rowVec bitValue)

def coordinate (E : Input) (g : Gen) (i : ℕ) : Bool :=
  if g.1 = 0 then (rowAt E g.2.1).getD i false
  else if g.1 = 1 then decide (i = g.2.1)
  else if g.1 = 2 then
    if i < g.2.2 then (rowAt E g.2.1).getD i false else false
  else false

theorem coordinate_exact (E : Input) (g : Generator (labels E)) (i : Fin E.1) :
    bitValue (coordinate E (genOf E g) i.val) = generatorLabel (labels E) g i := by
  cases g with
  | original k =>
    simp only [coordinate, genOf, NativeCodeExtras.original, ite_true, generatorLabel,
      NativeCodeExtras.rowAt_get E k, labels]
    rfl
  | basis k =>
    unfold coordinate genOf NativeCodeExtras.basis generatorLabel
    by_cases h : i = k
    · subst i
      simp [CVYBase.standard_apply_same, NativeBinarySelection.bitValue_true]
    · have he : i.val ≠ k.val := fun h' => h (Fin.ext h')
      simp [he, CVYBase.standard_apply_other h, NativeBinarySelection.bitValue_false]
  | auxiliary k j =>
    change bitValue (coordinate E (NativeCodeExtras.auxiliary k.val.val j.val) i.val) =
      CVYBase.prefixVector (labels E k.val) j.val i
    unfold coordinate NativeCodeExtras.auxiliary CVYBase.prefixVector
    rw [NativeCodeExtras.rowAt_get E k.val]
    change bitValue (if i.val < j.val then ((E.2.get k.val).getD i.val false) else false) =
      (if i.val < j.val then labels E k.val i else 0)
    split <;> rfl

end HaltingLCS.NativeStandaloneCodeLabels

#print axioms HaltingLCS.NativeStandaloneCodeLabels.coordinate_exact
