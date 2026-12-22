import NativeKernelBranchRows
import NativeKernelPartialMatrixLegal

/-! Native image bases for the three actual first-layer kernel views, in
the parameter-major/mask-major order of the emitted slot lists. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

namespace HaltingLCS.NativeKernelBranchImages

open Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting
open HaltingLCS.NativeConcreteKernel HaltingLCS.NativeConcreteKernelSetup HaltingLCS.NativeConcreteViewLabels
open HaltingLCS.NativeFieldMasks HaltingLCS.NativeKernelBranchImagesCore HaltingLCS.NativeKernelBranchRows
open HaltingLCS.NativeCoefficientRows HaltingLCS.NativeBinarySelection HaltingLCS.NativeBinaryNullspace
open HaltingLCS.NativeKernelLineImage HaltingLCS.NativeKernelLinkImage
open HaltingLCS.NativeKernelLineTable HaltingLCS.NativeKernelLinkTable
open ProjectionPCPFieldBitNativeCodec ProjectionPCPFieldBitNativeColumns
open CVY Tuple HaltingLCSKernelSampler HaltingLCSKernelCurveCorrection
open scoped BigOperators Matrix

def width (n d : ℕ) : ℕ := (d+1) * fieldWidth (kernelTarget n)

private theorem widthOrdinary_polytime :
    ComputableInPolyTime (fun n => width n (kernelDegree n)) encUnary encUnary :=
  unary_mul' (unary_add' kernelDegree_polytime (const 1))
    (fieldWidth_polytime.comp kernelTarget_polytime)

def ordinaryInput (n : ℕ) : NativeLegalLinearImage.Input :=
  (width n (kernelDegree n),[],kernelMatrix n)

def linkInput (n : ℕ) : NativeLegalLinearImage.Input :=
  (width n (kernelDegree n),[],kernelLinkMatrix n)

def ordinaryBasis (n : ℕ) : List Row := NativeLegalLinearImage.imageBasis (ordinaryInput n)

def linkBasis (n : ℕ) : List Row := NativeLegalLinearImage.imageBasis (linkInput n)

theorem ordinaryBasis_polytime : ComputableInPolyTime ordinaryBasis encUnary eRows :=
  NativeLegalLinearImage.imageBasis_polytime.comp
    (widthOrdinary_polytime.prod ((const []).prod kernelMatrix_polytime))

theorem linkBasis_polytime : ComputableInPolyTime linkBasis encUnary eRows :=
  NativeLegalLinearImage.imageBasis_polytime.comp
    (widthOrdinary_polytime.prod ((const []).prod kernelLinkMatrix_polytime))

noncomputable section

attribute [local instance] HaltingLCS.NativeConcreteKernel.nativeFintype
  HaltingLCS.NativeConcreteKernel.nativeDecEq

private theorem indexed_get {A : Type} {w : ℕ} (cols : List A) (f : Fin w → A)
    (h : cols = List.ofFn f) (he : cols.length = w) (j : Fin w) :
    cols.get (Fin.cast he.symm j) = f j := by
  subst cols
  change (List.ofFn f)[j.val]'(by simp) = _
  rw [List.getElem_ofFn]

private theorem reindex_noEquations {A T : Type} {n : ℕ} (e : A ≃ Fin n)
    (f : (A → F₂) → T) (w : T) :
    (∃ a, f a = w) ↔ ∃ a ∈ equations n [], f (a ∘ e) = w := by
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨a ∘ e.symm,by simp [equations_nil],?_⟩
    have hh : (a ∘ e.symm) ∘ e = a := by funext i; simp [Function.comp_def]
    rwa [hh]
  · rintro ⟨a,_,ha⟩
    exact ⟨a ∘ e,ha⟩

local notation "Bit" => ZMod 2

section LinkIndex

variable {k : ℕ} (M : Vector Bit (k+1))
variable [Fact (Irreducible (Modulus M))] [Fact ((Modulus M).Monic)]
    [Fact ((Modulus M).natDegree = k)]

def indexedLinkRow (hk : 0 < k) (d : ℕ) (hs : 1 ≤ Fintype.card (K M))
    (j : Fin (((2^k-1)*2^k)+((2^k-1)*2^k))) : Row :=
  match (linkSlots M hs).symm j with
  | .inl x => columnRow M hk d x.1.val x.2
  | .inr _ => columnRow M hk d 0 1

theorem indexedLinkRows (hk : 0 < k) (d : ℕ) (hs : 1 ≤ Fintype.card (K M)) :
    actualProofRows M hk d ++
      List.replicate (actualProofRows M hk d).length (columnRow M hk d 0 1) =
      List.ofFn (indexedLinkRow M hk d hs) :=
  linkRowList_indexed M hk d hs

end LinkIndex

section Emitted
variable {n : ℕ} (S : Selected n)
local notation "k₀" => fieldWidth (kernelTarget n)
local notation "q₀" => (2^k₀)
local notation "h₀" => Chosen.gridSide n
local notation "m₀" => Chosen.gridDimension n
local notation "Q" => K S.modulus
local notation "hk₀" => fieldWidth_pos (kernelTarget n)
local notation "d₀" => kernelDegree n

local instance : Fact (Irreducible (Modulus S.modulus)) := ⟨S.irreducible⟩
local instance : Fact (Modulus S.modulus).Monic := ⟨S.monic⟩
local instance : Fact ((Modulus S.modulus).natDegree = k₀) := ⟨S.degree⟩

def ordinaryRowAt (l : Line Q ((m₀+m₀)+1)) (j : Fin (q₀*q₀)) : Row :=
  let x := (lineSlots S.modulus l).symm j
  columnRow S.modulus hk₀ d₀ ((canonicalLinePoint S.modulus l).symm x.1) x.2

theorem ordinary_rows (l : Line Q ((m₀+m₀)+1)) :
    kernelMatrix n = List.ofFn (ordinaryRowAt S l) :=
  (emitted_matrix_exact S).trans (ordinaryRowList_indexed S.modulus hk₀ d₀ l)

theorem ordinarySize (l : Line Q ((m₀+m₀)+1)) : (kernelMatrix n).length = q₀*q₀ := by
  rw [ordinary_rows S l,List.length_ofFn]

def canonicalOrdinary (l : Line Q ((m₀+m₀)+1)) : l.val × Q ≃ Fin (kernelMatrix n).length :=
  atWidth (lineSlots S.modulus l) (kernelMatrix n) (ordinarySize S l)

private theorem ordinary_get (l : Line Q ((m₀+m₀)+1)) (t : l.val × Q) :
    (kernelMatrix n).get (canonicalOrdinary S l t) =
      columnRow S.modulus hk₀ d₀ ((canonicalLinePoint S.modulus l).symm t.1) t.2 := by
  change (kernelMatrix n).get (Fin.cast (ordinarySize S l).symm (lineSlots S.modulus l t)) = _
  rw [indexed_get _ _ (ordinary_rows S l) (ordinarySize S l) (lineSlots S.modulus l t)]
  unfold ordinaryRowAt
  rw [Equiv.symm_apply_apply]

theorem ordinaryBasis_span (l : Line Q ((m₀+m₀)+1)) :
    rowSpace (kernelMatrix n).length (ordinaryBasis n) =
      orderedSpace (canonicalOrdinary S l)
        (lineLegal (d := honestDegree h₀ m₀) l (lineCoord l)
          (fieldEncode (lambda S.modulus hk₀))) := by
  let j : Fin (d₀+1) × Fin k₀ ≃ Fin (width n d₀) := finProdFinEquiv
  change rowSpace _ (NativeLegalLinearImage.imageBasis
    (width n d₀,[],kernelMatrix n)) =
      orderedSpace (canonicalOrdinary S l) (lineLegal (d := d₀) l (lineCoord l)
        (fieldEncode (lambda S.modulus hk₀)))
  apply ordered_image (ans := fun b => lineAnswer S.modulus hk₀ l (b ∘ j))
  · simp
  · intro r hr
    rw [ordinary_rows S l] at hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    exact columnRow_size S.modulus hk₀ d₀ _ _
  · intro w
    rw [actualLegal_iff S.modulus hk₀ l d₀]
    exact reindex_noEquations j _ w
  · intro b t
    have h := readout_at_column S.modulus hk₀ d₀ ((canonicalLinePoint S.modulus l).symm t.1)
      t.2 b _ _ (ordinary_get S l t)
    exact h

theorem HasOne : 1 ≤ Fintype.card Q := by
  rw [nativeField_card S.modulus]
  exact Nat.one_le_pow _ _ (by decide)

def LinkSlots := Slot (B := Q) (firstLabels S.modulus (HasOne S)) ⊕
  Slot (B := Q) (firstLabels S.modulus (HasOne S))

attribute [local irreducible] kernelLinkMatrix actualProofRows columnRow fieldWidth kernelTarget

set_option diagnostics true in
set_option maxHeartbeats 150000 in
theorem link_rows :
    kernelLinkMatrix n = List.ofFn (indexedLinkRow S.modulus hk₀ d₀ (HasOne S)) := by
  have h₁ := emitted_link_exact S
  have h₂ := indexedLinkRows S.modulus hk₀ d₀ (HasOne S)
  exact h₁.trans h₂

theorem linkSize (T : Selected n) : (kernelLinkMatrix n).length = ((q₀-1)*q₀) + ((q₀-1)*q₀) := by
  rw [link_rows T,List.length_ofFn]

def canonicalLink : LinkSlots S ≃ Fin (kernelLinkMatrix n).length :=
  atWidth (linkSlots S.modulus (HasOne S)) (kernelLinkMatrix n) (linkSize S)

private theorem link_get (s : LinkSlots S) :
    (kernelLinkMatrix n).get (canonicalLink S s) =
      match s with
      | .inl x => columnRow S.modulus hk₀ d₀ x.1.val x.2
      | .inr _ => columnRow S.modulus hk₀ d₀ 0 1 := by
  change (kernelLinkMatrix n).get (Fin.cast (linkSize S).symm
    (linkSlots S.modulus (HasOne S) s)) = _
  rw [indexed_get _ _ (link_rows S) (linkSize S) (linkSlots S.modulus (HasOne S) s)]
  unfold indexedLinkRow
  rw [Equiv.symm_apply_apply]
  cases s <;> rfl

theorem linkBasis_span :
    rowSpace (kernelLinkMatrix n).length (linkBasis n) =
      orderedSpace (canonicalLink S) (legalLink (firstLabels S.modulus (HasOne S))
        (fieldEncode (lambda S.modulus hk₀)) (lambda S.modulus hk₀) 0 (honestDegree h₀ m₀)) := by
  let j : Fin (d₀+1) × Fin k₀ ≃ Fin (width n d₀) := finProdFinEquiv
  change rowSpace _ (NativeLegalLinearImage.imageBasis
    (width n d₀,[],kernelLinkMatrix n)) = orderedSpace (canonicalLink S)
      (legalLink (firstLabels S.modulus (HasOne S)) (fieldEncode (lambda S.modulus hk₀))
        (lambda S.modulus hk₀) 0 d₀)
  apply ordered_image (ans := fun b => linkAnswer S.modulus hk₀ _ (b ∘ j))
  · simp
  · intro r hr
    rw [link_rows S] at hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    unfold indexedLinkRow
    split <;> exact columnRow_size S.modulus hk₀ d₀ _ _
  · intro w
    rw [actualLegalLink_iff S.modulus hk₀]
    exact reindex_noEquations j _ w
  · intro a s
    rcases s with t | t
    · exact readout_at_column S.modulus hk₀ d₀ t.1.val t.2 a _ _ (link_get S (.inl t))
    · exact readout_at_column S.modulus hk₀ d₀ 0 1 a _ _ (link_get S (.inr t))

theorem linkNode_firstLabels (mat : List Row) :
    (actual S mat).linkNode = firstLabels S.modulus (HasOne S) := by
  funext i
  apply HaltingLCS.NativePartialResidual.wireInjective S.modulus
  rw [firstLabels_wire]
  change wire S.modulus 0 = Cslib.BitString.lowBits k₀ i.val
  have he : i.val = 0 := by omega
  rw [he,← HaltingLCS.NativePartialResidual.zeroExact S.modulus]
  simp [Cslib.BitString.lowBits,show Nat.testBit 0 = (fun _ => false) from funext (by simp),List.map_const']

theorem ordinaryBasis_span_actual (mat : List Row) (l : Line Q ((m₀+m₀)+1)) :
    rowSpace (kernelMatrix n).length (ordinaryBasis n) =
      orderedSpace (canonicalOrdinary S l)
        (legal (actual S mat).nodes (actual S mat).checkSpace (actual S mat).linkNode
          (honestDegree h₀ m₀) (actual S mat).encode (actual S mat).lambda lineCoord
          (.inl l : Query Q (Pt Q (m₀+m₀)) ((m₀+m₀)+1) n)) :=
  ordinaryBasis_span S l

theorem linkBasis_span_actual (mat : List Row) :
    ∃ slots : (Slot (B := Q) (actual S mat).linkNode ⊕
      Slot (B := Q) (actual S mat).linkNode) ≃ Fin (kernelLinkMatrix n).length,
      rowSpace (kernelLinkMatrix n).length (linkBasis n) =
        orderedSpace slots (legalLink (actual S mat).linkNode (actual S mat).encode
          (actual S mat).lambda ((actual S mat).linkNode 0) (honestDegree h₀ m₀)) := by
  have hzero : (actual S mat).linkNode 0 = 0 := rfl
  rw [hzero]
  change ∃ slots : (Slot (B := Q) (actual S mat).linkNode ⊕
    Slot (B := Q) (actual S mat).linkNode) ≃ Fin (kernelLinkMatrix n).length,
    rowSpace (kernelLinkMatrix n).length (linkBasis n) = orderedSpace slots
      (legalLink (actual S mat).linkNode (fieldEncode (lambda S.modulus hk₀))
        (lambda S.modulus hk₀) 0 (honestDegree h₀ m₀))
  rw [linkNode_firstLabels S mat]
  exact ⟨canonicalLink S,linkBasis_span S⟩

end Emitted
abbrev Core := NativeKernelPaddedInterpolation.Input

def partialInput (p : Core) : NativeLegalLinearImage.Input :=
  let n := NativeKernelPaddedInterpolation.size p
  let d := partialDegree n
  (width n d,NativeKernelPartialMatrix.constraintMatrix (p,d),partialReadout n)

def partialBasis (p : Core) : List Row := NativeLegalLinearImage.imageBasis (partialInput p)

theorem partialBasis_polytime :
    ComputableInPolyTime partialBasis NativeKernelPaddedInterpolation.encInput eRows := by
  let e := NativeKernelPaddedInterpolation.encInput
  have hn : ComputableInPolyTime NativeKernelPaddedInterpolation.size e encUnary := by
    unfold e NativeKernelPaddedInterpolation.encInput NativeKernelPaddedInterpolation.size
    fun_prop
  have hd := partialDegree_polytime.comp hn
  have hw := unary_mul' (unary_add' hd (const 1))
    ((fieldWidth_polytime.comp kernelTarget_polytime).comp hn)
  have hm := NativeKernelPartialMatrix.constraintMatrix_polytime.comp (id'.prod hd)
  have hr := partialReadout_polytime.comp hn
  exact NativeLegalLinearImage.imageBasis_polytime.comp (hw.prod (hm.prod hr))

section Partial

open NativeKernelPartialMatrixLegal (decodePolynomial actualPartialLegal_iff)
open Polynomial

variable {n : ℕ} (S : Selected n) (mat : List Row)
local notation "k₀" => fieldWidth (kernelTarget n)
local notation "q₀" => (2^k₀)
local notation "h₀" => Chosen.gridSide n
local notation "m₀" => Chosen.gridDimension n
local notation "p₀" => partialNodeCount h₀ m₀
local notation "D₀" => actual S mat
local notation "Q" => K S.modulus
local notation "hk₀" => fieldWidth_pos (kernelTarget n)
local notation "dₚ" => partialDegree n

local instance : Fact (Irreducible (Modulus S.modulus)) := ⟨S.irreducible⟩
local instance : Fact (Modulus S.modulus).Monic := ⟨S.monic⟩
local instance : Fact ((Modulus S.modulus).natDegree = k₀) := ⟨S.degree⟩

theorem partialRoom (rows : List Row) : p₀ ≤ Fintype.card Q := Nat.le_of_lt (actual S rows).punctured

def partialSlots : Slot (B := Q) (D₀).nodes ≃ Fin ((q₀-p₀)*q₀) :=
  puncturedSlots S.modulus (partialRoom S mat)

def partialRowAt (j : Fin ((q₀-p₀)*q₀)) : Row :=
  let x := (partialSlots S mat).symm j
  columnRow S.modulus hk₀ dₚ x.1.val x.2

theorem partial_rows : partialReadout n = List.ofFn (partialRowAt S mat) := by
  rw [partialReadout_exact S,partialSize_exact]
  exact puncturedRowList_indexed S.modulus hk₀ dₚ (partialRoom S mat)

theorem partialSlotCount (T : Selected n) (rows : List Row) : (partialReadout n).length = (q₀-p₀)*q₀ := by
  rw [partial_rows T rows,List.length_ofFn]

def canonicalPartial : Slot (B := Q) (D₀).nodes ≃ Fin (partialReadout n).length :=
  atWidth (partialSlots S mat) (partialReadout n) (partialSlotCount S mat)

private theorem partial_get (s : Slot (B := Q) (D₀).nodes) :
    (partialReadout n).get (canonicalPartial S mat s) = columnRow S.modulus hk₀ dₚ s.1.val s.2 := by
  change (partialReadout n).get (Fin.cast (partialSlotCount S mat).symm (partialSlots S mat s)) = _
  rw [indexed_get _ _ (partial_rows S mat) (partialSlotCount S mat) (partialSlots S mat s)]
  unfold partialRowAt
  rw [Equiv.symm_apply_apply]

private theorem evalSumScale {F I : Type} [Field F] [Algebra Bit F] [Fintype I]
    (x : F) (u : I → Bit) (P : I → Polynomial F) :
    (∑ i, u i • P i).eval x = ∑ i, u i • (P i).eval x := by
  change Polynomial.evalRingHom x _ = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact Polynomial.eval_smul ..

private theorem partialRead_decode (d : ℕ) (t b : Q) (a : V ((d+1)*k₀)) :
    readBit S.modulus hk₀ (a ∘ finProdFinEquiv) t b =
      fieldEncode (lambda S.modulus hk₀) b ((decodePolynomial S d a).eval t) := by
  rw [readBit_apply]
  unfold decodePolynomial
  rw [evalSumScale,map_sum]
  change (∑ i : Fin (d+1), ∑ j : Fin k₀,
    a (finProdFinEquiv (i,j)) * entry S.modulus hk₀ d t b (i,j)) = _
  rw [← Fintype.sum_prod_type
    (fun p : Fin (d+1) × Fin k₀ => a (finProdFinEquiv p) * entry S.modulus hk₀ d t b p)]
  apply Fintype.sum_equiv finProdFinEquiv
  intro i
  rw [Equiv.symm_apply_apply,map_smul]
  change _ = a (finProdFinEquiv i) * (fieldEncode (lambda S.modulus hk₀) b)
    ((NativeKernelPartialMatrix.coefficientMonomial S i).eval t)
  rw [NativeKernelPartialMatrix.coefficientMonomial,eval_monomial]
  rfl

theorem partialBasis_span (z : Pt Q (m₀+m₀)) :
    rowSpace (partialReadout n).length
      (partialBasis (NativeKernelPaddedInterpolation.fromActual S mat z)) =
      orderedSpace (canonicalPartial S mat) (legalCurve (D₀).nodes (D₀).encode
        (honestDegree h₀ m₀ * p₀) ((D₀).checkSpace z)) := by
  let input := NativeKernelPartialMatrix.fromActual S mat z dₚ
  rw [← partialDegree_exact n]
  change rowSpace _ (NativeLegalLinearImage.imageBasis
    (width n dₚ,NativeKernelPartialMatrix.constraintMatrix input,partialReadout n)) =
      orderedSpace (canonicalPartial S mat) (legalCurve (D₀).nodes (D₀).encode dₚ ((D₀).checkSpace z))
  apply ordered_image (ans := fun a s => (D₀).encode s.2 ((decodePolynomial S dₚ a).eval s.1.val))
  · intro r hr
    have he := NativeKernelPartialMatrix.constraintMatrix_exact S mat z dₚ
    change r ∈ NativeKernelPartialMatrix.constraintMatrix
      (NativeKernelPartialMatrix.fromActual S mat z dₚ) at hr
    rw [he] at hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    exact List.length_ofFn
  · intro r hr
    rw [partial_rows S mat] at hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    exact columnRow_size S.modulus hk₀ dₚ _ _
  · intro w
    exact actualPartialLegal_iff S mat z dₚ w
  · intro a s
    have he := readout_at_column S.modulus hk₀ dₚ s.1.val s.2 a _ _ (partial_get S mat s)
    rw [he,partialRead_decode S]
    rfl

end Partial

end
end HaltingLCS.NativeKernelBranchImages

#print axioms HaltingLCS.NativeKernelBranchImages.ordinaryBasis_polytime
#print axioms HaltingLCS.NativeKernelBranchImages.linkBasis_polytime
#print axioms HaltingLCS.NativeKernelBranchImages.ordinaryBasis_span
#print axioms HaltingLCS.NativeKernelBranchImages.linkBasis_span
#print axioms HaltingLCS.NativeKernelBranchImages.linkNode_firstLabels

#print axioms HaltingLCS.NativeKernelBranchImages.partialBasis_polytime
#print axioms HaltingLCS.NativeKernelBranchImages.partialBasis_span

#print axioms HaltingLCS.NativeKernelBranchImages.ordinaryBasis_span_actual
#print axioms HaltingLCS.NativeKernelBranchImages.linkBasis_span_actual
