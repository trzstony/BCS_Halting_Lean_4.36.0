import NativeActualHonestRows
import NativeRootAmbientBasis
import NativeGeneralComparisonRecordedRows

/-! Read the dense honest basis directly from the actual catalogue data.
The original label names are the initial segment of the unchanged dense
namespace. Local legality is a separate check on these same stored rows. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500
namespace HaltingLCS.NativeActualRootRecorded

open Papers.LowTotalDegree.BCSHalting HaltingLCSCodeView
open NativeRootKernelChecks (Input compileInput labels checks)
open NativeRootAmbientBasis (basisInputs basisInputs_length basisInputs_raw row_width)
open NativeKernelPartialMatrix (rowAt)
open NativeCompleteHonestCatalogue (data tables)
open NativeKernelNestedViews (denseNameCount globalCount)
open NativeNestedHonestTable (fromCoefficientViews)
open NativeActualHonestRows (honestRow_length honestRow_input)
open NativeCoefficientRows (Row)
open NativeBinarySelection (rowVec bitValue)
open NativeGeneralComparison (recordedLinear recordedLinear_single recordedLinear_legal
  recordedLinear_designated)
open Matrix
open scoped BigOperators

noncomputable section

abbrev actualOuter (x : Input) := NativeKernelPacketTable.outer (compileInput x)

abbrev denseWidth (x : Input) := denseNameCount (actualOuter x)

def emittedRows (x : Input) : List Row := tables (data x).1

theorem actualOuter_inputWidth (x : Input) : (actualOuter x).1 = (labels x).length := rfl

theorem catalogue_denseWidth (x : Input) : (data x).2.1.1 = denseWidth x := rfl

theorem emittedRows_length (x : Input) : (emittedRows x).length = x.1 := by
  simp only [emittedRows, data, tables, List.length_map, basisInputs_length]

attribute [local irreducible] compileInput NativeKernelPacketTable.outer basisInputs labels checks

theorem emittedRow_exact (x : Input) (i : Fin (emittedRows x).length) :
    (emittedRows x).get i = fromCoefficientViews
      (((labels x).length, checks x, rowAt (labels x,i.val)), (actualOuter x).2) := by
  let ii : Fin x.1 := i.cast (emittedRows_length x)
  have hi : i.val <
      ((basisInputs x).map (fun b => fromCoefficientViews (b,(actualOuter x).2))).length :=
    i.isLt
  have hj : i.val < (basisInputs x).length := by
    rw [basisInputs_length]
    exact ii.isLt
  have h : (basisInputs x)[i.val]'hj =
      ((labels x).length,checks x,rowAt (labels x,i.val)) :=
    basisInputs_raw x ii
  change ((basisInputs x).map (fun b => fromCoefficientViews (b,(actualOuter x).2)))[i.val]'hi = _
  rw [List.getElem_map]
  exact congrArg (fun b => fromCoefficientViews (b,(actualOuter x).2)) h

theorem emittedRow_width (x : Input) (i : Fin (emittedRows x).length) :
    ((emittedRows x).get i).length = denseWidth x := by
  rw [emittedRow_exact]
  exact (honestRow_length _ _).trans (congrArg denseNameCount
    (Prod.ext (actualOuter_inputWidth x).symm rfl))

theorem emittedRows_width (x : Input) : ∀ b ∈ emittedRows x, b.length = denseWidth x := by
  intro b hb
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hb
  exact emittedRow_width x i

theorem labels_le_denseWidth (x : Input) : (labels x).length ≤ denseWidth x := by
  change (labels x).length ≤ globalCount (actualOuter x).1 + _
  rw [← actualOuter_inputWidth x]
  exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

def designated (x : Input) : Fin (labels x).length ↪ Fin (denseWidth x) :=
  Fin.castLEEmb (labels_le_denseWidth x)

@[simp] theorem designated_val (x : Input) (j : Fin (labels x).length) :
    (designated x j).val = j.val := rfl

theorem emittedRow_bit (x : Input) (i : Fin (emittedRows x).length) (j : Fin (labels x).length) :
    ((emittedRows x).get i).getD (designated x j).val false =
      ((labels x).get j).getD i.val false := by
  rw [emittedRow_exact]
  change (fromCoefficientViews (((labels x).length,checks x,rowAt (labels x,i.val)),
    (actualOuter x).2)).getD j.val false = _
  rw [honestRow_input ((labels x).length,checks x,rowAt (labels x,i.val)) (actualOuter x).2 j]
  have hj : j.val < (rowAt (labels x,i.val)).length := by
    simpa only [row_width] using j.isLt
  rw [List.getD_eq_getElem _ _ hj]
  simp only [rowAt,List.getElem_map,List.get_eq_getElem]

theorem emittedRow_designated (x : Input) (i : Fin (emittedRows x).length)
    (j : Fin (labels x).length) :
    rowVec (denseWidth x) ((emittedRows x).get i) (designated x j) =
      rowVec x.1 ((labels x).get j) (i.cast (emittedRows_length x)) :=
  congrArg bitValue (emittedRow_bit x i j)

/-- The exact short word fed into the honest table is a codeword of the
computed root check matrix. This is separate from legality in dense views. -/
theorem ambientBasis_satisfies_checks (x : Input) (hw : ∀ b ∈ labels x, b.length = x.1)
    (i : Fin x.1) : rowVec (labels x).length (rowAt (labels x,i.val)) ∈
      NativeBinaryNullspace.equations (labels x).length (checks x) := by
  rw [NativeRootAmbientBasis.rowAt_exact, NativeRootKernelChecks.checks_exact x hw]
  exact ⟨Pi.single i 1,rfl⟩

abbrev recorded (x : Input) : Word (emittedRows x).length →ₗ[ZMod 2] Word (denseWidth x) :=
  recordedLinear (denseWidth x) (emittedRows x)

theorem recorded_single (x : Input) (i : Fin (emittedRows x).length) :
    recorded x (Pi.single i 1) = rowVec (denseWidth x) ((emittedRows x).get i) :=
  recordedLinear_single _ _ (emittedRows_width x) i

def linear (x : Input) : Word x.1 →ₗ[ZMod 2] Word (denseWidth x) :=
  (recorded x).comp (LinearMap.funLeft (ZMod 2) (ZMod 2)
    (fun i => i.cast (emittedRows_length x)))

theorem linear_label (x : Input) (a : Word x.1) (j : Fin (labels x).length) :
    linear x a (designated x j) = NativeLegalLinearImage.readout x.1 (labels x) a j := by
  change recorded x (fun i => a (i.cast (emittedRows_length x))) (designated x j) = _
  rw [recordedLinear_designated (emittedRows x) (emittedRows_width x) (designated x)
    (fun j i => rowVec x.1 ((labels x).get j) (i.cast (emittedRows_length x)))
    (emittedRow_designated x)]
  change (∑ i : Fin (emittedRows x).length,
    a (i.cast (emittedRows_length x)) * rowVec x.1 ((labels x).get j)
      (i.cast (emittedRows_length x))) = rowVec x.1 ((labels x).get j) ⬝ᵥ a
  rw [dotProduct_comm,dotProduct]
  exact Fintype.sum_equiv (finCongr (emittedRows_length x)) _ _ (fun _ => rfl)

theorem linear_readout (x : Input) (a : Word x.1) :
    linear x a ∘ designated x = NativeLegalLinearImage.readout x.1 (labels x) a :=
  funext (linear_label x a)

theorem linear_legal (x : Input) {R : Type} (V : Views (denseWidth x) R)
    (hLegal : ∀ (i : Fin (emittedRows x).length) r,
      restrict V r (rowVec (denseWidth x) ((emittedRows x).get i)) ∈ V.legal r)
    (a : Word x.1) (r : R) : restrict V r (linear x a) ∈ V.legal r :=
  recordedLinear_legal V (emittedRows x) (emittedRows_width x) hLegal
    (fun i => a (i.cast (emittedRows_length x))) r

end
end HaltingLCS.NativeActualRootRecorded

#print axioms HaltingLCS.NativeActualRootRecorded.actualOuter_inputWidth
#print axioms HaltingLCS.NativeActualRootRecorded.catalogue_denseWidth
#print axioms HaltingLCS.NativeActualRootRecorded.emittedRows_length
#print axioms HaltingLCS.NativeActualRootRecorded.emittedRow_exact
#print axioms HaltingLCS.NativeActualRootRecorded.emittedRow_width
#print axioms HaltingLCS.NativeActualRootRecorded.emittedRows_width
#print axioms HaltingLCS.NativeActualRootRecorded.labels_le_denseWidth
#print axioms HaltingLCS.NativeActualRootRecorded.designated_val
#print axioms HaltingLCS.NativeActualRootRecorded.emittedRow_bit
#print axioms HaltingLCS.NativeActualRootRecorded.emittedRow_designated
#print axioms HaltingLCS.NativeActualRootRecorded.ambientBasis_satisfies_checks
#print axioms HaltingLCS.NativeActualRootRecorded.recorded_single
#print axioms HaltingLCS.NativeActualRootRecorded.linear_label
#print axioms HaltingLCS.NativeActualRootRecorded.linear_readout
#print axioms HaltingLCS.NativeActualRootRecorded.linear_legal
