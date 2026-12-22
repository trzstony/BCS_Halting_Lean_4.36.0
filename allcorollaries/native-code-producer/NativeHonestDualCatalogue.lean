import NativeBinaryNullspaceCorrect
import NativeCodeScopedTags
import NativePointTables
import NativeBinarySelectionCorrect
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 3000

/-! Serialize the honest dual labels of the very same tagged comparison
questions as the Fourier compiler. The rows are the honest answers to
the original coefficient dual basis, not a table over all functionals. -/
namespace HaltingLCS.NativeHonestDualCatalogue

open Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree.Tuple
open HaltingLCS.NativeCodeFourierWords (Name Mask encName rowOf)
open HaltingLCS.NativeCodeScopedTags (Catalogue encCatalogue)
open HaltingLCS.NativeCoefficientRows HaltingLCS.NativeBinarySelection HaltingLCS.NativeBinaryNullspace
open Cslib.BitString (listDot enumList)

abbrev Question := ℕ × (ℕ × (Bool × (ℕ × List Mask)))
abbrev Request := ℕ × List Question
abbrev Entry := Name × Mask

def encQuestion : Question ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encBool (encPair encNat eRows)))
def encRequest : Request ↪ List Bool :=
  encPair encUnary (encList encQuestion)
def encEntry : Entry ↪ List Bool := encPair encName encBits

def masks (q : Question) : List Mask :=
  (nativeBoundedEnumeration (q.1,q.2.1)).filter (fun p => p.any id)

theorem masks_polytime : ComputableInPolyTime masks encQuestion eRows := by
  have h : ComputableInPolyTime (id : Question → Question) encQuestion encQuestion := id'
  let e := encPair encQuestion encBits
  have hM := nativeBoundedEnumeration_polytime.comp (h.fst'.prod h.snd'.fst')
  have hNZ : ComputableInPolyTime (fun p : Question × Mask => p.2.any id) e encBool :=
    bitsAnyWithInput (snd encQuestion encBits) (snd e encBool)
  exact filterWithInput hM hNZ

def label (x : Question × Mask) : Mask :=
  x.1.2.2.2.2.map fun row => listDot row x.2

theorem label_polytime : ComputableInPolyTime label (encPair encQuestion encBits) encBits := by
  let e := encPair encQuestion encBits
  have hRows := (fst encQuestion encBits).snd'.snd'.snd'.snd'
  have hMask := snd encQuestion encBits
  have hDot := bitsListDot (snd e encBits) (hMask.comp (fst e encBits))
  exact mapToBitsWithInput hRows hDot

def entry (x : Question × Mask) : Entry :=
  ((x.1.2.2.1,x.1.2.2.2.1,x.2),label x)

theorem entry_polytime : ComputableInPolyTime entry (encPair encQuestion encBits) encEntry := by
  have hq := (fst encQuestion encBits).snd'.snd'
  have hm := snd encQuestion encBits
  exact (hq.fst'.prod (hq.snd'.fst'.prod hm)).prod label_polytime

def entries (q : Question) : List Entry := (masks q).map (fun p => entry (q,p))

theorem entries_polytime : ComputableInPolyTime entries encQuestion (encList encEntry) :=
  mapWithInput masks_polytime entry_polytime

def ordered (qs : List Question) : List Entry := qs.flatMap entries

theorem ordered_polytime : ComputableInPolyTime ordered (encList encQuestion) (encList encEntry) :=
  flatMapWithInput id' (entries_polytime.comp (snd (encList encQuestion) encQuestion))

def produce (x : Request) : Catalogue × NativeCodeExtras.Input :=
  let es := ordered x.2
  (es.map Prod.fst, (x.1, es.map Prod.snd))

theorem produce_polytime :
    ComputableInPolyTime produce encRequest (encPair encCatalogue NativeCodeExtras.encInput) := by
  have h := ordered_polytime.comp (snd encUnary (encList encQuestion))
  have hC := (map (fst encName encBits)).comp h
  have hV := (map (snd encName encBits)).comp h
  exact hC.prod ((fst encUnary (encList encQuestion)).prod hV)

theorem masks_exact (q : Question) (h : 2 ^ q.2.1 ≤ nativeLayoutFieldBudget q.1) :
    masks q = (enumList q.2.1).filter (fun p => p.any id) := by
  simp only [masks, nativeBoundedEnumeration, nativeBoundedWidth_exact h]

theorem masks_mem (q : Question) (h : 2 ^ q.2.1 ≤ nativeLayoutFieldBudget q.1) (p : Mask) :
    p ∈ masks q ↔ p.length = q.2.1 ∧ p.any id = true := by
  rw [masks_exact q h, List.mem_filter]
  exact and_congr_left' Cslib.BitString.mem_enumList

theorem entries_mem (q : Question) (h : 2 ^ q.2.1 ≤ nativeLayoutFieldBudget q.1) (p : Mask)
    (hl : p.length = q.2.1) (hn : p.any id = true) :
    ((q.2.2.1,q.2.2.2.1,p),label (q,p)) ∈ entries q :=
  List.mem_map.mpr ⟨p,(masks_mem q h p).mpr ⟨hl,hn⟩,rfl⟩

theorem catalogue_lengths (x : Request) :
    (produce x).1.length = (produce x).2.2.length := by simp [produce]

theorem catalogue_label (x : Request) (j : Fin (ordered x.2).length) :
    ((produce x).1.getD j.val (false,0,[]),(produce x).2.2.getD j.val []) =
      (ordered x.2).get j := by
  simp only [produce]
  rw [List.getD_eq_getElem _ _ (by simp),
    List.getD_eq_getElem _ _ (by simp)]
  simp only [List.getElem_map]
  rfl

/-- Reading the label coordinate at dual basis index `j` is exactly
pairing the honest answer to that dual basis vector with the mask. -/
theorem label_bit_exact (q : Question) (p : Mask)
    (hRows : ∀ row ∈ q.2.2.2.2, row.length = q.2.1)
    (hp : p.length = q.2.1) (j : Fin q.2.2.2.2.length) :
    rowVec q.2.2.2.2.length (label (q,p)) j =
      rowFunctional q.2.1 (rowVec q.2.1 (q.2.2.2.2.get j)) (rowVec q.2.1 p) := by
  have hL : (label (q,p)).length = q.2.2.2.2.length := by simp [label]
  rw [rowVec_getElem hL j]
  change bitValue ((q.2.2.2.2.map (fun r => listDot r p))[j.val]'(by simp)) = _
  rw [List.getElem_map]
  exact rowDot (hRows _ (List.get_mem ..)) hp

open scoped BigOperators

def honestRows {n k : ℕ} (H : V n →ₗ[F₂] V k) : List Mask :=
  List.ofFn (fun j => rowOf (H (Pi.single j 1)))

theorem honestRows_get {n k : ℕ} (H : V n →ₗ[F₂] V k) (j : Fin n) :
    (honestRows H)[j.val]'(by simp [honestRows]) = rowOf (H (Pi.single j 1)) := by
  simp [honestRows]

theorem rowVec_rowOf {n : ℕ} (x : V n) : rowVec n (rowOf x) = x := by
  funext j
  rw [rowVec_getElem (by simp [rowOf]) j]
  change bitValue ((List.ofFn (fun i => nativeFieldBit (x i)))[j.val]'(by simp)) = _
  rw [List.getElem_ofFn]
  exact HaltingLCS.NativeDetectorFidelity.bitZ_nativeFieldBit (x j)

/-- The label denotes the represented vector itself: pairing it with any
coefficient functional gives the corresponding bit of the honest answer. -/
theorem label_character_exact {n k : ℕ} (H : V n →ₗ[F₂] V k)
    (budget : ℕ) (side : Bool) (q : ℕ) (p : Mask) (hp : p.length = k) :
    rowFunctional n (rowVec n (label ((budget,k,side,q,honestRows H),p))) =
      (rowFunctional k (rowVec k p)).comp H := by
  let K : Question := (budget,k,side,q,honestRows H)
  have hn : K.2.2.2.2.length = n := by simp [K,honestRows]
  have hrow (r : Mask) (hr : r ∈ K.2.2.2.2) : r.length = k := by
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
    simp [rowOf]
  apply (Pi.basisFun F₂ (Fin n)).ext
  intro j
  simp only [Pi.basisFun_apply,LinearMap.comp_apply]
  have h := label_bit_exact K p hrow hp (Fin.cast hn.symm j)
  have L : (label (K,p)).length = n := by simp [label,K,honestRows]
  have he : rowVec n (label (K,p)) j =
      rowVec K.2.2.2.2.length (label (K,p)) (Fin.cast hn.symm j) := by
    rw [rowVec_getElem L j, rowVec_getElem (by simpa [hn] using L)]
    rfl
  rw [← he] at h
  have hj : K.2.2.2.2.get (Fin.cast hn.symm j) = rowOf (H (Pi.single j 1)) := by
    simp only [K, honestRows, List.get_eq_getElem, List.getElem_ofFn]
    exact congrArg (fun i : Fin n => rowOf (H (Pi.single i 1))) (Fin.ext rfl)
  rw [hj,rowVec_rowOf] at h
  simpa [K,rowFunctional,dotProduct_comm] using h


end HaltingLCS.NativeHonestDualCatalogue

#print axioms HaltingLCS.NativeHonestDualCatalogue.produce_polytime
#print axioms HaltingLCS.NativeHonestDualCatalogue.catalogue_label
#print axioms HaltingLCS.NativeHonestDualCatalogue.label_bit_exact

#print axioms HaltingLCS.NativeHonestDualCatalogue.label_character_exact
