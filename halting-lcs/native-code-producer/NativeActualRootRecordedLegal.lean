import NativeActualRootRecorded
import NativeActualNestedRobust
import NativeKernelHonestTableCanonical

/-! The literal dense honest row is legal at each ordinal of the actual
two-layer kernel. The first layer's ordered local answer supplies the
second layer's input, including all repeated slots. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 160000
set_option maxRecDepth 1400

namespace HaltingLCS.NativeActualRootRecordedLegal

open Papers.LowTotalDegree.BCSHalting CVY HaltingLCSCodeView
open NativeConcreteKernelSetup
open NativeKernelCanonicalTable NativeKernelOrderedDraws
open NativeActualNestedShape NativeActualNestedRobust
open NativeKernelNestedViews (globalCount auxWidth)
open NativeRootMassArithmetic (Fraction)
open NativeCoefficientRows (Row)
open NativeBinarySelection (rowVec bitValue)
open NativeBinaryNullspace (equations)
open NativeKernelHonestTable (honestTable honestTable_length)
open NativeNestedKernelInput (innerData)
open NativeNestedHonestTable (localRaw orderedInput nOuter name gather_getD wired_honest_lookup)
open NativeNestedDenseModel (LocalSize innerName)

attribute [local irreducible] NativeConcreteViewLaw.canonicalViews honestTable ordinal
  nth auxWidth NativeKernelViews.table NativeKernelFourierBudget.budget
  NativeRootKernelChecks.labels NativeRootKernelChecks.checks
  NativeKernelHonestTable.suffixCount NativeBinaryNullspace.basisProgram
  NativeFieldMasks.fieldWidth NativeFieldMasks.kernelTarget

noncomputable section

theorem indexed_honest_legal {n : ℕ} (S : Selected n) (mat : List Row) (b : Row)
    (hn : 0 < n) (hmat : mat.length ≤ n) (μ : PMF (Fin n))
    (hb : rowVec n b ∈ equations n mat) (t : Fin (layerCount n)) :
    restrict (indexedViews S mat) t (rowVec (globalCount n) (honestTable (n,mat,b))) ∈
      (indexedViews S mat).legal t := by
  let Y := NativeKernelCanonicalEmission.V S mat
  let q := ordinal S t
  have H := NativeKernelHonestTable.honestTable_canonical_legal S mat b hn hmat μ hb q
  have E : restrict (indexedViews S mat) t (rowVec (globalCount n) (honestTable (n,mat,b))) =
      fun j : Fin (Y.width q) => bitValue ((honestTable (n,mat,b)).getD (Y.index q j).val false) := by
    funext j
    rfl
  rw [E]
  exact H

private theorem ofFn_through_cast {A : Type} {a b : ℕ} (h : a = b) (f : Fin b → A) :
    List.ofFn (f ∘ Fin.cast h) = List.ofFn f := by
  subst b
  rfl

private theorem get_map_ofFn {A B : Type} {k : ℕ} (f : Fin k → A) (g : A → B)
    (j : Fin k) :
    ((List.ofFn f).map g).get ⟨j.val,by simpa only [List.length_map,List.length_ofFn] using j.isLt⟩ =
      g (f j) := by
  simp only [List.get_eq_getElem,List.getElem_map,List.getElem_ofFn]

variable {n : ℕ} (S : Selected n) (mat : List Row) (budget : ℕ)
variable (μs : Fin n → Fraction)
local notation "W" => ws S mat budget μs
local notation "I" => Fin (ws S mat budget μs).length
local notation "o" => outerAt S mat budget μs
local notation "L" => outerArity S mat budget μs
local notation "slots" => outerSlots S mat budget μs
local notation "X" => outerModel S mat budget μs
local notation "T" => innerIndex S mat budget μs
local notation "N" => globalCount n + (W).sum

theorem outerWidths_eq :
    NativeKernelNestedViews.widths (List.ofFn o) = W :=
  congrArg NativeKernelNestedViews.widths
    (ofFn_through_cast (ws_length S mat budget μs) (nth S mat budget μs))

variable (b : Row)

def innerRaw (i : I) : NativeKernelHonestTable.Raw :=
  localRaw (honestTable (n,mat,b), innerData (o i))

theorem inner_raw_legal (hn : 0 < n) (hmat : mat.length ≤ n) (μ : PMF (Fin n))
    (hb : rowVec n b ∈ equations n mat) (i : I) :
    rowVec (L i) (innerRaw S mat budget μs b i).2.2 ∈
      equations (L i) (innerData (o i)).2.2.1 := by
  have hh := indexed_honest_legal S mat b hn hmat μ hb (outerIndex S mat budget μs i)
  change restrict X i (rowVec (globalCount n) (honestTable (n,mat,b))) ∈ (X).legal i at hh
  let h := outer_witness S mat budget μs i
  have he : NativeKernelCoordinateCast.toWidth h.size_eq
      (rowVec (L i) (innerRaw S mat budget μs b i).2.2) =
      restrict X i (rowVec (globalCount n) (honestTable (n,mat,b))) := by
    funext j
    let k := Fin.cast h.size_eq.symm j
    have hk := congrFun (NativeNestedHonestTable.localRaw_input
      (honestTable (n,mat,b)) (innerData (o i))) k
    change rowVec (L i) (innerRaw S mat budget μs b i).2.2 k =
      bitValue ((honestTable (n,mat,b)).getD ((slots i).get k) false) at hk
    change rowVec (L i) (innerRaw S mat budget μs b i).2.2 k =
      bitValue ((honestTable (n,mat,b)).getD ((X).index i j).val false)
    have hslot : (slots i).get k = ((X).index i (Fin.cast h.size_eq k)).val :=
      h.exactIndex k
    rw [hk, hslot]
    have hj : Fin.cast h.size_eq k = j := by
      apply Fin.ext
      rfl
    rw [hj]
  rw [local_equations S mat budget μs i]
  change NativeKernelCoordinateCast.toWidth h.size_eq
    (rowVec (L i) (innerRaw S mat budget μs b i).2.2) ∈ (X).legal i
  rwa [he]

theorem dense_restrict (inner : ∀ i : I, Selected (L i)) (i : I) (t : T i) :
    restrict (dense S mat budget μs inner) ⟨i,t⟩
      (rowVec N (NativeNestedHonestTable.fromCoefficientViews ((n,mat,b),List.ofFn o))) =
    restrict (innerModel S mat budget μs inner i) t
      (rowVec (LocalSize slots i) (honestTable (innerRaw S mat budget μs b i))) := by
  funext j
  let P := orderedInput ((n,mat,b),List.ofFn o)
  have hi : i.val < P.2.length := by
    change i.val < ((List.ofFn o).map innerData).length
    simpa only [List.length_map,List.length_ofFn] using i.isLt
  let a : Fin P.2.length := ⟨i.val,hi⟩
  have hv : P.2.get a = innerData (o i) := get_map_ofFn o innerData i
  have hw : NativeNestedHonestTable.widths P.2 = W := by
    change NativeNestedHonestTable.widths ((List.ofFn o).map innerData) = W
    rw [NativeActualHonestRows.widths_exact]
    exact outerWidths_eq S mat budget μs
  have hN : nOuter P.1 = globalCount n := by
    change n + NativeKernelHonestTable.suffixCount n = n + auxWidth n
    rw [NativeActualHonestRows.suffix_exact]
  have hs : ∀ z ∈ (P.2.get a).2.1, z < nOuter P.1 := by
    rw [hv,hN]
    exact outer_bound S mat budget μs i
  let k := (innerModel S mat budget μs inner i).index t j
  have hName : (innerName slots (outer_bound S mat budget μs) i k).val = name P a k.val := by
    rw [name,hw,hN,hv]
    exact NativeNestedDenseEquiv.liftName_numeric (globalCount n) W (slots i) i
      (outer_bound S mat budget μs i) k
  have hRaw : localRaw (honestTable P.1,P.2.get a) = innerRaw S mat budget μs b i := by
    rw [hv]
    rfl
  have hLength : (honestTable (innerRaw S mat budget μs b i)).length = LocalSize slots i := by
    rw [honestTable_length]
    change L i + NativeKernelHonestTable.suffixCount (L i) = L i + (W).get i
    rw [NativeActualHonestRows.suffix_exact, width_at]
    rfl
  have hk : k.val < (honestTable (localRaw (honestTable P.1,P.2.get a))).length := by
    rw [hRaw,hLength]
    exact k.isLt
  have hh := wired_honest_lookup P a k.val hs hk
  rw [hRaw] at hh
  change bitValue ((NativeNestedHonestTable.table P).getD
      (innerName slots (outer_bound S mat budget μs) i k).val false) =
    bitValue ((honestTable (innerRaw S mat budget μs b i)).getD k.val false)
  rw [hName,hh]

theorem dense_honest_legal (inner : ∀ i : I, Selected (L i))
    (hn : 0 < n) (hmat : mat.length ≤ n) (μ : PMF (Fin n))
    (hb : rowVec n b ∈ equations n mat) (s : Σ i, T i) :
    restrict (dense S mat budget μs inner) s
      (rowVec N (NativeNestedHonestTable.fromCoefficientViews ((n,mat,b),List.ofFn o))) ∈
      (dense S mat budget μs inner).legal s := by
  rcases s with ⟨i,t⟩
  rw [dense_restrict]
  let _ : Nonempty (Fin (L i)) := ⟨⟨0,outer_pos S mat budget μs i⟩⟩
  exact indexed_honest_legal (inner i) (innerData (o i)).2.2.1
    (innerRaw S mat budget μs b i).2.2 (outer_pos S mat budget μs i)
    (NativeNestedKernelInput.innerData_rows (o i)) (bitUniform (Fin (L i)))
    (inner_raw_legal S mat budget μs b hn hmat μ hb i) t

end

section Emitted

open NativeRootKernelChecks (Input compileInput labels checks checks_count)
open NativeActualRootRecorded (actualOuter actualOuter_inputWidth denseWidth emittedRows
  emittedRows_length emittedRow_exact ambientBasis_satisfies_checks)

variable (x : Input)
local notation "n₀" => (labels x).length
local notation "A₀" => checks x
local notation "B₀" => NativeKernelFourierBudget.budget n₀
variable (S₀ : Selected (labels x).length) (μ₀ : Fin (labels x).length → Fraction)
local notation "W₀" => ws S₀ A₀ B₀ μ₀
local notation "o₀" => outerAt S₀ A₀ B₀ μ₀
local notation "I₀" => Fin (ws S₀ A₀ B₀ μ₀).length
local notation "L₀" => outerArity S₀ A₀ B₀ μ₀
local notation "T₀" => innerIndex S₀ A₀ B₀ μ₀
local notation "N₀" => globalCount n₀ + (W₀).sum

theorem emittedOuter_exact (hm : List.ofFn μ₀ = (compileInput x).2) :
    (actualOuter x).2 = List.ofFn o₀ := by
  change NativeKernelViews.table ((B₀,n₀,A₀),(compileInput x).2) = _
  rw [← hm, NativeKernelCanonicalTable.exactTable S₀ A₀ B₀ μ₀]
  exact (ofFn_through_cast (ws_length S₀ A₀ B₀ μ₀) (nth S₀ A₀ B₀ μ₀)).symm

theorem emitted_denseWidth (hm : List.ofFn μ₀ = (compileInput x).2) :
    denseWidth x = N₀ := by
  change globalCount (actualOuter x).1 +
    (NativeKernelNestedViews.widths (actualOuter x).2).sum = _
  rw [actualOuter_inputWidth,emittedOuter_exact x S₀ μ₀ hm,outerWidths_eq]

/-- Local legality of every stored ambient-dual basis row, at every
actual nested ordinal. The mass-vector premise identifies the input
list of fractions, not an additional assumption on the honest rows. -/
theorem emitted_basis_legal (inner : ∀ i : I₀, Selected (L₀ i))
    (hm : List.ofFn μ₀ = (compileInput x).2) (hn : 0 < n₀)
    (hw : ∀ b ∈ labels x, b.length = x.1) (μ : PMF (Fin n₀))
    (j : Fin (emittedRows x).length) (s : Σ i, T₀ i) :
    restrict (dense S₀ A₀ B₀ μ₀ inner) s (rowVec N₀ ((emittedRows x).get j)) ∈
      (dense S₀ A₀ B₀ μ₀ inner).legal s := by
  rw [emittedRow_exact, emittedOuter_exact x S₀ μ₀ hm]
  exact dense_honest_legal S₀ A₀ B₀ μ₀ _ inner hn (checks_count x) μ
    (ambientBasis_satisfies_checks x hw (j.cast (emittedRows_length x))) s

end Emitted
end HaltingLCS.NativeActualRootRecordedLegal

#print axioms HaltingLCS.NativeActualRootRecordedLegal.indexed_honest_legal
#print axioms HaltingLCS.NativeActualRootRecordedLegal.outerWidths_eq
#print axioms HaltingLCS.NativeActualRootRecordedLegal.inner_raw_legal
#print axioms HaltingLCS.NativeActualRootRecordedLegal.dense_restrict
#print axioms HaltingLCS.NativeActualRootRecordedLegal.dense_honest_legal
#print axioms HaltingLCS.NativeActualRootRecordedLegal.emittedOuter_exact
#print axioms HaltingLCS.NativeActualRootRecordedLegal.emitted_denseWidth
#print axioms HaltingLCS.NativeActualRootRecordedLegal.emitted_basis_legal
