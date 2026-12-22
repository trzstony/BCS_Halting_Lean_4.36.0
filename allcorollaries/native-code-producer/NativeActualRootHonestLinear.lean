import NativeActualRootRecordedLegal

/-! Honest linear input for the actual comparison chart. The domain is
the serialized catalogue's ambient basis and the codomain is the dense
nested kernel's numeric namespace. The width cast changes no names. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 240000
set_option maxRecDepth 1600

namespace HaltingLCS.NativeActualRootHonestLinear

open Papers.LowTotalDegree.BCSHalting CVY HaltingLCSCodeView
open NativeRootKernelChecks (Input compileInput labels checks)
open NativeCompleteHonestCatalogue (data tables)
open NativeActualRootRecorded (denseWidth emittedRows emittedRow_width emittedRows_width
  emittedRow_bit recorded recorded_single)
open NativeActualRootRecordedLegal (emitted_denseWidth emitted_basis_legal)
open NativeBinarySelection (rowVec rowVec_getElem bitValue)
open NativeRootMassArithmetic (Fraction)
open NativeConcreteKernelSetup (Selected)
open NativeActualNestedShape (ws dense outerArity innerIndex)
open NativeKernelNestedViews (globalCount)
open NativeKernelCanonicalTable (numericInput numericInput_val)
open NativeCodeFourierWords (rowOf)
open Papers.LowTotalDegree.Tuple (nativeFieldBit)
open NativeGeneralComparison (recordedLinear_designated recordedLinear_legal)
open Matrix

noncomputable section

attribute [local irreducible] data NativeKernelPacketTable.outer labels checks
  NativeKernelCanonicalTable.nth NativeKernelNestedViews.auxWidth
  NativeFieldMasks.fieldWidth NativeFieldMasks.kernelTarget NativeKernelFourierBudget.budget

private theorem pull_single {k u : ℕ} (e : k = u) (i : Fin u) :
    (Pi.single i (1 : ZMod 2) ∘ Fin.cast e) = Pi.single (Fin.cast e.symm i) 1 := by
  subst u
  rfl

private theorem ofFn_get_cast {A : Type} (xs : List A) {u : ℕ} (e : xs.length = u) :
    List.ofFn (fun i : Fin u => xs.get (Fin.cast e.symm i)) = xs := by
  subst u
  exact List.ofFn_get xs

private theorem rowOf_vec (N : ℕ) (xs : List Bool) (h : xs.length = N) :
    rowOf (rowVec N xs) = xs := by
  apply List.ext_getElem (by simp [rowOf,h])
  intro i hi hj
  have hiN : i < N := by rwa [← h]
  simp only [rowOf,List.getElem_ofFn]
  change nativeFieldBit (rowVec N xs ⟨i,hiN⟩) = xs[i]
  rw [rowVec_getElem h]
  cases xs[i] <;> rfl

private def castViews {a b : ℕ} {R : Type} (e : a = b) (V : Views a R) : Views b R where
  width := V.width
  positive := V.positive
  index := fun r j => Fin.cast e (V.index r j)
  legal := V.legal

variable (x : Input)

abbrev ambientWidth : ℕ := (data x).1.1.length

theorem rows_count : (emittedRows x).length = ambientWidth x := by
  simp only [emittedRows,tables,List.length_map]

theorem ambientWidth_exact : ambientWidth x = x.1 :=
  (rows_count x).symm.trans (NativeActualRootRecorded.emittedRows_length x)

theorem tables_eq_emitted : tables (data x).1 = emittedRows x := rfl

attribute [local irreducible] emittedRows

def label (j : Fin (labels x).length) : Word (ambientWidth x) :=
  rowVec (ambientWidth x) ((labels x).get j)

variable (S : Selected (labels x).length) (μs : Fin (labels x).length → Fraction)

local notation "n" => (labels x).length
local notation "mat" => checks x
local notation "B" => NativeKernelFourierBudget.budget n
local notation "W" => ws S mat B μs
local notation "I" => Fin (ws S mat B μs).length
local notation "T" => innerIndex S mat B μs
local notation "L" => outerArity S mat B μs
local notation "U" => ambientWidth x
local notation "N" => globalCount n + (W).sum

def qInput (j : Fin n) : Fin N :=
  NativeNestedDenseModel.outerName (widths := W) (numericInput S j)

theorem qInput_val (j : Fin n) : (qInput x S μs j).val = j.val :=
  (NativeNestedDenseEquiv.equiv_input (globalCount n) W (numericInput S j)).trans
    (numericInput_val S j)

theorem hWidth (hm : List.ofFn μs = (compileInput x).2) : (data x).2.1.1 = N :=
  (NativeActualRootRecorded.catalogue_denseWidth x).trans (emitted_denseWidth x S μs hm)

variable (hm : List.ofFn μs = (compileInput x).2)

theorem qInput_cast (j : Fin n) :
    Fin.cast (emitted_denseWidth x S μs hm).symm (qInput x S μs j) =
      NativeActualRootRecorded.designated x j :=
  Fin.ext (qInput_val x S μs j)

/-- The exact linear extension of the emitted tables, transported only by
casts on the length of the basis list and on the dense width. -/
def g : Word U →ₗ[ZMod 2] Word N :=
  (LinearMap.funLeft (ZMod 2) (ZMod 2)
    (Fin.cast (emitted_denseWidth x S μs hm).symm)).comp
    ((recorded x).comp (LinearMap.funLeft (ZMod 2) (ZMod 2) (Fin.cast (rows_count x))))

theorem g_single (i : Fin U) :
    g x S μs hm (Pi.single i 1) =
      rowVec N ((emittedRows x).get (Fin.cast (rows_count x).symm i)) := by
  change (recorded x (Pi.single i 1 ∘ Fin.cast (rows_count x))) ∘
    Fin.cast (emitted_denseWidth x S μs hm).symm = _
  rw [pull_single,recorded_single]
  rfl

theorem hTables :
    tables (data x).1 = List.ofFn (fun i : Fin U => rowOf (g x S μs hm (Pi.single i 1))) := by
  rw [tables_eq_emitted x]
  calc
    _ = List.ofFn (fun i : Fin U => (emittedRows x).get (Fin.cast (rows_count x).symm i)) :=
      (ofFn_get_cast (emittedRows x) (rows_count x)).symm
    _ = _ := by
      apply congrArg List.ofFn
      funext i
      rw [g_single]
      have h := (emittedRow_width x (Fin.cast (rows_count x).symm i)).trans
        (emitted_denseWidth x S μs hm)
      exact (rowOf_vec N _ h).symm

theorem hEval (a : Word U) (j : Fin n) :
    g x S μs hm a (qInput x S μs j) = a ⬝ᵥ label x j := by
  change recorded x (fun i => a (Fin.cast (rows_count x) i))
    (Fin.cast (emitted_denseWidth x S μs hm).symm (qInput x S μs j)) = _
  rw [qInput_cast x S μs hm j]
  have hb (i : Fin (emittedRows x).length) (j : Fin n) :
      rowVec (denseWidth x) ((emittedRows x).get i) (NativeActualRootRecorded.designated x j) =
      label x j (Fin.cast (rows_count x) i) :=
    congrArg bitValue (emittedRow_bit x i j)
  rw [recordedLinear_designated (emittedRows x) (emittedRows_width x)
    (NativeActualRootRecorded.designated x) (fun j i => label x j (Fin.cast (rows_count x) i)) hb]
  simp only [dotProduct]
  exact Fintype.sum_equiv (finCongr (rows_count x)) _ _ (fun _ => rfl)

theorem hg (inner : ∀ i : I, Selected (L i)) (hn : 0 < n)
    (hw : ∀ b ∈ labels x, b.length = x.1) (μ : PMF (Fin n))
    (a : Word U) (r : Σ i, T i) :
    restrict (dense S mat B μs inner) r (g x S μs hm a) ∈ (dense S mat B μs inner).legal r := by
  let V := castViews (emitted_denseWidth x S μs hm).symm (dense S mat B μs inner)
  have hb (j : Fin (emittedRows x).length) (s : Σ i, T i) :
      restrict V s (rowVec (denseWidth x) ((emittedRows x).get j)) ∈ V.legal s := by
    have H := emitted_basis_legal x S μs inner hm hn hw μ j s
    exact H
  have H := recordedLinear_legal V (emittedRows x) (emittedRows_width x) hb
    (fun i => a (Fin.cast (rows_count x) i)) r
  exact H

end
end HaltingLCS.NativeActualRootHonestLinear

#print axioms HaltingLCS.NativeActualRootHonestLinear.rows_count
#print axioms HaltingLCS.NativeActualRootHonestLinear.ambientWidth_exact
#print axioms HaltingLCS.NativeActualRootHonestLinear.tables_eq_emitted
#print axioms HaltingLCS.NativeActualRootHonestLinear.qInput_val
#print axioms HaltingLCS.NativeActualRootHonestLinear.hWidth
#print axioms HaltingLCS.NativeActualRootHonestLinear.qInput_cast
#print axioms HaltingLCS.NativeActualRootHonestLinear.g_single
#print axioms HaltingLCS.NativeActualRootHonestLinear.hTables
#print axioms HaltingLCS.NativeActualRootHonestLinear.hEval
#print axioms HaltingLCS.NativeActualRootHonestLinear.hg
