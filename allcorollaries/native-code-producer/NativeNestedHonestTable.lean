import NativeNestedDenseNames
import NativeKernelHonestTable
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.GetD

/-! The honest nested assignment stores the complete first kernel table
once, then the proof-only suffix of every inner kernel, in view occurrence
order. Inner inputs read the same first-layer Boolean names, even if a
view repeats a name. The public widths are independent of the assignment. -/
set_option autoImplicit false
set_option maxHeartbeats 650000

namespace HaltingLCS.NativeNestedHonestTable

open Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeCoefficientRows (Row)
open HaltingLCS.NativeBinarySelection (rowVec bitValue)
open HaltingLCS.NativeNestedKernelInput (OrderedView encOrderedView innerData innerData_polytime)
open HaltingLCS.NativeLegalViewPackets (CoefficientView encCoefficientView)
open HaltingLCS.NativeKernelHonestTable
open HaltingLCS.NativeNestedDenseNames (offset)

attribute [local irreducible] NativeKernelHonestTable.suffixCount
  NativeKernelHonestTable.proofSuffix NativeKernelHonestTable.honestTable

abbrev Gather := Row × List ℕ
def encGather : Gather ↪ List Bool := encPair encBits (encList encNat)

def gather (x : Gather) : Row := x.2.map fun b => x.1.getD b false

/-- Saturate at the end of the row, where lookup already returns the
default. An arbitrarily large binary name never creates a unary word. -/
private theorem readName_polytime :
    ComputableInPolyTime (fun p : Row × ℕ => p.1.getD p.2 false)
      (encPair encBits encNat) encBool :=
  listGetD_binary (encA := encBool) false (fst encBits encNat) (snd encBits encNat)

theorem gather_polytime : ComputableInPolyTime gather encGather encBits := by
  have h : ComputableInPolyTime (id : Gather → Gather) encGather encGather := id'
  have hb := h.fst'.comp (fst encGather encNat)
  exact mapToBitsWithInput h.snd' (readName_polytime.comp (hb.prod (snd encGather encNat)))

@[simp] theorem gather_length (outer : Row) (slots : List ℕ) :
    (gather (outer,slots)).length = slots.length := by
  simp [gather]

theorem gather_getD (outer : Row) (slots : List ℕ) (i : Fin slots.length) :
    (gather (outer,slots)).getD i.val false = outer.getD (slots.get i) false := by
  rw [List.getD_eq_getElem _ _ (by simpa only [gather_length] using i.isLt)]
  simp [gather, List.get_eq_getElem]

theorem gather_repeated (outer : Row) (slots : List ℕ) (i j : Fin slots.length)
    (h : slots.get i = slots.get j) :
    (gather (outer,slots)).getD i.val false = (gather (outer,slots)).getD j.val false := by
  rw [gather_getD, gather_getD, h]

abbrev AtView := Row × OrderedView
def encAtView : AtView ↪ List Bool := encPair encBits encOrderedView

def localRaw (x : AtView) : Raw :=
  (x.2.2.1.length,x.2.2.2.1,gather (x.1,x.2.2.1))

theorem localRaw_polytime : ComputableInPolyTime localRaw encAtView encRaw := by
  have hb := fst encBits encOrderedView
  have hv := snd encBits encOrderedView
  have hs := hv.snd'.fst'
  exact ((length_list encNat).comp hs).prod
    (hv.snd'.snd'.fst'.prod (gather_polytime.comp (hb.prod hs)))

theorem localRaw_input (outer : Row) (v : OrderedView) :
    rowVec v.2.1.length (localRaw (outer,v)).2.2 =
      fun j : Fin v.2.1.length => bitValue (outer.getD (v.2.1.get j) false) := by
  funext j
  exact congrArg bitValue (gather_getD outer v.2.1 j)

@[noinline] def block (x : AtView) : Row := proofSuffix (localRaw x)

theorem block_polytime : ComputableInPolyTime block encAtView encBits :=
  proofSuffix_polytime.comp localRaw_polytime

@[simp] theorem block_length (outer : Row) (v : OrderedView) :
    (block (outer,v)).length = suffixCount v.2.1.length :=
  proofSuffix_length (localRaw (outer,v))

abbrev Prepared := Row × List OrderedView
def encPrepared : Prepared ↪ List Bool := encPair encBits (encList encOrderedView)

@[noinline] def blocks (x : Prepared) : List Row := x.2.map fun v => block (x.1,v)

theorem blocks_polytime : ComputableInPolyTime blocks encPrepared (encList encBits) := by
  have hb := (fst encBits (encList encOrderedView)).comp (fst encPrepared encOrderedView)
  exact mapWithInput (snd encBits (encList encOrderedView))
    (block_polytime.comp (hb.prod (snd encPrepared encOrderedView)))

def widths (vs : List OrderedView) : List ℕ :=
  vs.map fun v => suffixCount v.2.1.length

theorem widths_polytime :
    ComputableInPolyTime widths (encList encOrderedView) (encList encNat) := by
  have hv := snd (encList encOrderedView) encOrderedView
  have hn := (length_list encNat).comp hv.snd'.fst'
  exact mapWithInput id' (unary_to_binary.comp (suffixCount_polytime.comp hn))

@[simp] theorem widths_length (vs : List OrderedView) : (widths vs).length = vs.length := by
  simp [widths]

theorem blocks_widths (outer : Row) (vs : List OrderedView) :
    (blocks (outer,vs)).map List.length = widths vs := by
  simp [blocks, widths, List.map_map, Function.comp_def]

abbrev Input := Raw × List OrderedView
def encInput : Input ↪ List Bool := encPair encRaw (encList encOrderedView)

@[noinline] def prepare (x : Input) : Prepared := (honestTable x.1,x.2)

theorem prepare_polytime : ComputableInPolyTime prepare encInput encPrepared :=
  (honestTable_polytime.comp (fst encRaw (encList encOrderedView))).prod
    (snd encRaw (encList encOrderedView))

def table (x : Input) : Row := (prepare x).1 ++ (blocks (prepare x)).flatten

theorem table_polytime : ComputableInPolyTime table encInput encBits :=
  bitsAppend prepare_polytime.fst' (bitsFlatten (blocks_polytime.comp prepare_polytime))

/-- Convert coefficient views to actual inner check matrices by the native
nullspace routine before assembling an assignment. -/
abbrev CoeffInput := Raw × List CoefficientView
def encCoeffInput : CoeffInput ↪ List Bool := encPair encRaw (encList encCoefficientView)

def orderedInput (x : CoeffInput) : Input := (x.1,x.2.map innerData)

theorem orderedInput_polytime : ComputableInPolyTime orderedInput encCoeffInput encInput :=
  (fst encRaw (encList encCoefficientView)).prod
    (mapWithInput (snd encRaw (encList encCoefficientView))
      (innerData_polytime.comp (snd encCoeffInput encCoefficientView)))

def fromCoefficientViews (x : CoeffInput) : Row := table (orderedInput x)

theorem fromCoefficientViews_polytime :
    ComputableInPolyTime fromCoefficientViews encCoeffInput encBits :=
  table_polytime.comp orderedInput_polytime

def nOuter (p : Raw) : ℕ := p.1 + suffixCount p.1

theorem nOuter_polytime : ComputableInPolyTime nOuter encRaw encNat := by
  have hn := fst encUnary (encPair (encList encBits) encBits)
  exact unary_to_binary.comp (unary_add' hn (suffixCount_polytime.comp hn))

theorem outer_length (p : Raw) : (honestTable p).length = nOuter p :=
  honestTable_length p

theorem table_length (x : Input) :
    (table x).length = nOuter x.1 + (widths x.2).sum := by
  rw [table, List.length_append, List.length_flatten]
  change (honestTable x.1).length + ((blocks (honestTable x.1,x.2)).map List.length).sum = _
  rw [outer_length, blocks_widths]

theorem table_get_outer (x : Input) (j : ℕ) (hj : j < nOuter x.1) :
    (table x).getD j false = (honestTable x.1).getD j false := by
  unfold table prepare
  exact List.getD_append _ _ _ _ (by rw [outer_length]; exact hj)

theorem table_get_input (x : Input) (j : ℕ) (hj : j < x.1.1) :
    (table x).getD j false = x.1.2.2.getD j false := by
  have hn : j < nOuter x.1 := hj.trans_le (Nat.le_add_right ..)
  have hp : j < (inputPrefix x.1).length := by rwa [inputPrefix_length]
  rw [table_get_outer _ _ hn, honestTable_eq, List.getD_append _ _ _ _ hp,
    inputPrefix_getD _ _ hj]

private theorem flatten_get_block {A : Type} (L : List (List A)) (i : ℕ)
    (hi : i < L.length) (j : ℕ) (hj : j < L[i].length) (d : A) :
    L.flatten.getD (offset (L.map List.length) i + j) d = L[i].getD j d := by
  have hd : L.flatten.getD (offset (L.map List.length) i + j) d =
      (L.flatten.drop (offset (L.map List.length) i)).getD j d := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [hd, offset, List.drop_sum_flatten, List.drop_eq_getElem_cons hi, List.flatten_cons]
  exact List.getD_append _ _ _ _ hj

theorem table_get_proof (x : Input) (i : Fin x.2.length) (j : ℕ)
    (hj : j < suffixCount (x.2.get i).2.1.length) :
    (table x).getD (nOuter x.1 + (offset (widths x.2) i.val + j)) false =
      (block (honestTable x.1,x.2.get i)).getD j false := by
  let L := blocks (honestTable x.1,x.2)
  have hi : i.val < L.length := by simp [L,blocks]
  have hb : L[i.val] = block (honestTable x.1,x.2.get i) := by
    simp [L,blocks,List.get_eq_getElem]
  have h := flatten_get_block L i.val hi j (by rwa [hb,block_length]) false
  change ((honestTable x.1) ++ L.flatten).getD
    (nOuter x.1 + (offset (widths x.2) i.val + j)) false = _
  rw [List.getD_append_right _ _ _ _ (by rw [outer_length]; omega), outer_length,
    Nat.add_sub_cancel_left]
  simpa only [show L.map List.length = widths x.2 from blocks_widths _ _, hb] using h

def name (x : Input) (i : Fin x.2.length) (j : ℕ) : ℕ :=
  NativeNestedDenseNames.wired (((widths x.2,nOuter x.1),(i.val,(x.2.get i).2.1)),j)

abbrev NameInput := Input × (ℕ × ℕ)
def encNameInput : NameInput ↪ List Bool := encPair encInput (encPair encUnary encUnary)

def nameD (x : NameInput) : ℕ :=
  let v := x.1.2.getD x.2.1 (0,[],[],(0,1))
  NativeNestedDenseNames.wired (((widths x.1.2,nOuter x.1.1),(x.2.1,v.2.1)),x.2.2)

theorem name_polytime :
    ComputableInPolyTime nameD encNameInput encNat := by
  let e := encPair encUnary encUnary
  have hx := fst encInput e
  have hq := snd encInput e
  have hv := listGetDWithInput hx.snd' hq.fst' (0,[],[],(0,1))
  exact NativeNestedDenseNames.wired_polytime.comp
    ((((widths_polytime.comp hx.snd').prod (nOuter_polytime.comp hx.fst')).prod
      (hq.fst'.prod hv.snd'.fst')).prod hq.snd')

theorem nameD_exact (x : Input) (i : Fin x.2.length) (j : ℕ) :
    nameD (x,i.val,j) = name x i j := by
  unfold nameD name
  rw [List.getD_eq_get _ _ i]

theorem name_bound (x : Input) (i : Fin x.2.length) (j : ℕ)
    (hs : ∀ b ∈ (x.2.get i).2.1, b < nOuter x.1)
    (hj : j < (x.2.get i).2.1.length + suffixCount (x.2.get i).2.1.length) :
    name x i j < (table x).length := by
  rw [table_length]
  by_cases hin : j < (x.2.get i).2.1.length
  · let k : Fin (x.2.get i).2.1.length := ⟨j,hin⟩
    change name x i k.val < _
    rw [name, NativeNestedDenseNames.wired_input _ _ _ _ k]
    exact (hs _ (List.get_mem _ _)).trans_le (Nat.le_add_right ..)
  · let v := j - (x.2.get i).2.1.length
    let k : Fin (widths x.2).length := ⟨i.val,by simpa only [widths_length] using i.isLt⟩
    have hw : (widths x.2).get k = suffixCount (x.2.get i).2.1.length := by
      simp [widths, List.get_eq_getElem, k]
    have hge : (x.2.get i).2.1.length ≤ j := Nat.le_of_not_gt hin
    have he : j = (x.2.get i).2.1.length + v := (Nat.add_sub_of_le hge).symm
    have hv : v < (widths x.2).get k := by
      rw [hw]
      rw [he] at hj
      exact Nat.lt_of_add_lt_add_left hj
    rw [name, he, NativeNestedDenseNames.wired_proof]
    exact NativeNestedDenseNames.indexed_bound (widths x.2) (nOuter x.1) k v hv

theorem wired_input_reuse (x : Input) (i : Fin x.2.length)
    (j : Fin (x.2.get i).2.1.length)
    (hj : ((x.2.get i).2.1.get j) < nOuter x.1) :
    (table x).getD (name x i j.val) false =
      (gather (honestTable x.1,(x.2.get i).2.1)).getD j.val false := by
  rw [name, NativeNestedDenseNames.wired_input _ _ _ _ j, table_get_outer _ _ hj,
    gather_getD _ _ j]

theorem wired_proof_lookup (x : Input) (i : Fin x.2.length)
    (j : ℕ) (hj : j < suffixCount (x.2.get i).2.1.length) :
    (table x).getD (name x i ((x.2.get i).2.1.length+j)) false =
      (honestTable (localRaw (honestTable x.1,x.2.get i))).getD
        ((x.2.get i).2.1.length+j) false := by
  rw [name, NativeNestedDenseNames.wired_proof, table_get_proof _ _ _ hj,
    honestTable_eq (localRaw (honestTable x.1,x.2.get i))]
  rw [List.getD_append_right _ _ _ _ (by rw [inputPrefix_length]; change
    (x.2.get i).2.1.length ≤ (x.2.get i).2.1.length+j; omega), inputPrefix_length]
  change (block (honestTable x.1,x.2.get i)).getD j false =
    (block (honestTable x.1,x.2.get i)).getD
      ((x.2.get i).2.1.length+j-(x.2.get i).2.1.length) false
  rw [Nat.add_sub_cancel_left]

/-- At every local coordinate the densely wired table agrees with the
inner honest table. The slot-bound assumption is precisely what says the
ordered view refers to names of the outer kernel. -/
theorem wired_honest_lookup (x : Input) (i : Fin x.2.length) (j : ℕ)
    (hs : ∀ b ∈ (x.2.get i).2.1, b < nOuter x.1)
    (hj : j < (honestTable (localRaw (honestTable x.1,x.2.get i))).length) :
    (table x).getD (name x i j) false =
      (honestTable (localRaw (honestTable x.1,x.2.get i))).getD j false := by
  by_cases hin : j < (x.2.get i).2.1.length
  · let k : Fin (x.2.get i).2.1.length := ⟨j,hin⟩
    have h := wired_input_reuse x i k (hs _ (List.get_mem _ _))
    change (table x).getD (name x i j) false = _ at h
    have hpre : j < (inputPrefix (localRaw (honestTable x.1,x.2.get i))).length := by
      rw [inputPrefix_length]
      exact hin
    rw [h, honestTable_eq (localRaw (honestTable x.1,x.2.get i)),
      List.getD_append _ _ _ _ hpre, inputPrefix_getD _ _ hin]
    rfl
  · have hlen : (honestTable (localRaw (honestTable x.1,x.2.get i))).length =
        (x.2.get i).2.1.length + suffixCount (x.2.get i).2.1.length :=
      honestTable_length _
    rw [hlen] at hj
    have hk : j - (x.2.get i).2.1.length < suffixCount (x.2.get i).2.1.length := by omega
    have he : (x.2.get i).2.1.length + (j - (x.2.get i).2.1.length) = j := by omega
    simpa only [he] using wired_proof_lookup x i _ hk

def localName (x : Input) (i : Fin x.2.length)
    (hs : ∀ b ∈ (x.2.get i).2.1, b < nOuter x.1)
    (j : Fin (honestTable (localRaw (honestTable x.1,x.2.get i))).length) :
    Fin (table x).length :=
  ⟨name x i j.val, name_bound x i j.val hs (by
    exact Nat.lt_of_lt_of_le j.isLt (Nat.le_of_eq (honestTable_length _)))⟩

theorem wired_rowVec (x : Input) (i : Fin x.2.length)
    (hs : ∀ b ∈ (x.2.get i).2.1, b < nOuter x.1) :
    rowVec (table x).length (table x) ∘ localName x i hs =
      rowVec (honestTable (localRaw (honestTable x.1,x.2.get i))).length
        (honestTable (localRaw (honestTable x.1,x.2.get i))) := by
  funext j
  exact congrArg bitValue (wired_honest_lookup x i j.val hs j.isLt)

end HaltingLCS.NativeNestedHonestTable

#print axioms HaltingLCS.NativeNestedHonestTable.gather_polytime
#print axioms HaltingLCS.NativeNestedHonestTable.fromCoefficientViews_polytime
#print axioms HaltingLCS.NativeNestedHonestTable.table_length
#print axioms HaltingLCS.NativeNestedHonestTable.table_get_input
#print axioms HaltingLCS.NativeNestedHonestTable.name_bound
#print axioms HaltingLCS.NativeNestedHonestTable.wired_input_reuse
#print axioms HaltingLCS.NativeNestedHonestTable.wired_proof_lookup
#print axioms HaltingLCS.NativeNestedHonestTable.wired_honest_lookup
#print axioms HaltingLCS.NativeNestedHonestTable.wired_rowVec
