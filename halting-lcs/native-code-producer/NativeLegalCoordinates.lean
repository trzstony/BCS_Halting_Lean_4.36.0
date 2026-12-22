import NativeBinaryNullspaceBasis
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 3600
set_option linter.unnecessarySimpa false

/-! Serialize coordinates in a computed legal-answer basis. Reuse the
homogeneous nullspace algorithm: tack on the target answer as the last
column and select the first kernel basis vector whose last bit is one.
This avoids a second elimination implementation. -/
namespace HaltingLCS.NativeLegalCoordinates

open Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeBinarySelection HaltingLCS.NativeCoefficientRows
open HaltingLCS.NativeBinaryNullspace Submodule
open scoped BigOperators

abbrev Input := List Row × Row
def encInput : Input ↪ List Bool := encPair eRows encBits

def slot (basis : List Row) (j : ℕ) : Row := basis.map (fun b => b.getD j false)
def column (x : Input × ℕ) : Row := slot x.1.1 x.2 ++ [x.1.2.getD x.2 false]

def augmented (x : Input) : List Row :=
  (List.range x.2.length).map (fun j => column (x,j))

theorem slot_polytime :
    ComputableInPolyTime (fun x : List Row × ℕ => slot x.1 x.2) (encPair eRows encUnary) encBits := by
  let e := encPair eRows encUnary
  have h := bitsGetDWithInput (snd e encBits)
    ((snd eRows encUnary).comp (fst e encBits)) false
  exact mapToBitsWithInput (fst eRows encUnary) h

theorem column_polytime : ComputableInPolyTime column (encPair encInput encUnary) encBits := by
  let h := fst encInput encUnary
  let j := snd encInput encUnary
  have hSlot := slot_polytime.comp (h.fst'.prod j)
  have hb := bitsGetDWithInput h.snd' j false
  have hb' := listToBits.comp (hb.cons' (const []))
  exact bitsAppend hSlot hb'

theorem augmented_polytime : ComputableInPolyTime augmented encInput eRows := by
  have h := range.comp ((length_list encBool).comp (bitsToList.comp (snd eRows encBits)))
  exact mapWithInput h column_polytime

def augmentedBasis (x : Input) : List Row := basisProgram (x.1.length+1,augmented x)

theorem augmentedBasis_polytime : ComputableInPolyTime augmentedBasis encInput eRows := by
  have hWidth := unary_add' ((length_list encBits).comp (fst eRows encBits)) (const 1)
  exact basisProgram_polytime.comp (hWidth.prod augmented_polytime)

def selected (x : Input) : Row :=
  ((augmentedBasis x).filter (fun b => b.getD x.1.length false)).headD []

def coordinates (x : Input) : Row := (selected x).take x.1.length

theorem selected_polytime : ComputableInPolyTime selected encInput encBits := by
  let e := encPair encInput encBits
  have hWidth := (length_list encBits).comp (fst eRows encBits)
  have hLast := bitsGetDWithInput (snd encInput encBits) (hWidth.comp (fst encInput encBits)) false
  exact listHeadDWithInput (filterWithInput augmentedBasis_polytime hLast) (const [])

theorem coordinates_polytime : ComputableInPolyTime coordinates encInput encBits :=
  bitsTakeWithInput selected_polytime ((length_list encBits).comp (fst eRows encBits))

def linearAnswer (basis : List Row) (m : ℕ) : V basis.length →ₗ[F₂] V m :=
  LinearMap.pi (fun j => rowFunctional _ (rowVec _ (slot basis j.val)))

private theorem column_width (x : Input) (j : ℕ) :
    (column (x,j)).length = x.1.length+1 := by simp [column,slot]

private theorem augmented_width (x : Input) (r : Row) (hr : r ∈ augmented x) :
    r.length = x.1.length+1 := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hr
  exact column_width x j

private theorem basis_width (x : Input) (r : Row) (hr : r ∈ augmentedBasis x) :
    r.length = x.1.length+1 :=
  (scan_bounded _ (projectedRows (x.1.length+1,augmented x))).2.2.2 r hr

private theorem dot_append {n : ℕ} (a : Row) (v : V (n+1)) (ha : a.length = n) (b : Bool) :
    rowVec (n+1) (a ++ [b]) ⬝ᵥ v =
      rowVec n a ⬝ᵥ (fun i => v i.castSucc) + bitValue b * v (Fin.last n) := by
  have hw : (a ++ [b]).length = n+1 := by simp [ha]
  rw [dotProduct, Fin.sum_univ_castSucc, dotProduct]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [rowVec_getElem hw, rowVec_getElem ha]
    have hi : i.val < a.length := ha.symm ▸ i.isLt
    simp only [Fin.val_castSucc, List.getElem_append_left hi]
  · rw [rowVec_getElem hw]
    simp [List.getElem_append_right,ha]

private theorem f₂_add_zero (a b : F₂) : a + b = 0 ↔ a = b := by
  have haa : a+a=0 := by rw [← two_mul, show (2 : F₂) = 0 from by decide, zero_mul]
  constructor
  · intro h
    have hc := congrArg (fun z => a+z) h
    simpa only [← add_assoc, haa, zero_add, add_zero] using hc.symm
  · rintro rfl
    exact haa

private theorem kernel_iff (x : Input) (v : V (x.1.length+1)) (hl : v (Fin.last x.1.length) = 1) :
    v ∈ equations (x.1.length+1) (augmented x) ↔
      linearAnswer x.1 x.2.length (fun i => v i.castSucc) = rowVec x.2.length x.2 := by
  rw [mem_equations]
  constructor
  · intro hv
    funext j
    have hw := hv (column (x,j.val))
      (List.mem_map.mpr ⟨j.val,List.mem_range.mpr j.isLt,rfl⟩)
    change rowVec _ (slot x.1 j.val ++ [x.2.getD j.val false]) ⬝ᵥ v = 0 at hw
    rw [dot_append _ _ (by simp [slot]),hl,mul_one] at hw
    change rowVec _ (slot x.1 j.val) ⬝ᵥ (fun i => v i.castSucc) = rowVec x.2.length x.2 j
    exact ((f₂_add_zero _ _).mp hw).trans (by
      rw [rowVec_getElem rfl j, List.getD_eq_getElem _ _ j.isLt])
  · intro hv r hr
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
    let i : Fin x.2.length := ⟨j,List.mem_range.mp hj⟩
    have he := congrFun hv i
    change rowVec _ (slot x.1 j) ⬝ᵥ (fun k => v k.castSucc) = rowVec x.2.length x.2 i at he
    change rowVec _ (slot x.1 j ++ [x.2.getD j false]) ⬝ᵥ v = 0
    rw [dot_append _ _ (by simp [slot]),hl,mul_one]
    apply (f₂_add_zero _ _).mpr
    exact he.trans (by rw [rowVec_getElem rfl i, List.getD_eq_getElem _ _ i.isLt])

private theorem exists_marked_row (x : Input)
    (h : rowVec x.2.length x.2 ∈ LinearMap.range (linearAnswer x.1 x.2.length)) :
    ∃ r ∈ augmentedBasis x, r.getD x.1.length false = true := by
  obtain ⟨c,hc⟩ := h
  let u := Fin.snoc (α := fun _ : Fin (x.1.length+1) => F₂) c (1 : F₂)
  have hLast : u (Fin.last x.1.length) = 1 := Fin.snoc_last _ _
  have hu : u ∈ equations (x.1.length+1) (augmented x) :=
    (kernel_iff x u hLast).mpr (by simpa only [u, Fin.snoc_castSucc] using hc)
  rw [← basisProgram_span _ _ (augmented_width x)] at hu
  change u ∈ rowSpace _ (augmentedBasis x) at hu
  by_contra! hn
  let ev : V (x.1.length+1) →ₗ[F₂] F₂ := LinearMap.proj (Fin.last x.1.length)
  have hsub : rowSpace _ (augmentedBasis x) ≤ ev.ker := by
    apply span_le.mpr
    rintro _ ⟨r,hr,rfl⟩
    apply LinearMap.mem_ker.mpr
    change rowVec _ r (Fin.last x.1.length) = 0
    rw [rowVec_getElem (basis_width x r hr)]
    have hd := hn r hr
    rw [List.getD_eq_getElem _ _ (by rw [basis_width x r hr]; omega)] at hd
    simp only [Fin.val_last]
    cases hh : r[x.1.length]'(by rw [basis_width x r hr]; omega)
    · exact bitValue_false
    · exact (hd hh).elim
  exact one_ne_zero (hLast.symm.trans (LinearMap.mem_ker.mp (hsub hu)))

theorem coordinates_exact (x : Input)
    (h : rowVec x.2.length x.2 ∈ LinearMap.range (linearAnswer x.1 x.2.length)) :
    (coordinates x).length = x.1.length ∧
      linearAnswer x.1 x.2.length (rowVec x.1.length (coordinates x)) = rowVec x.2.length x.2 := by
  let rs := (augmentedBasis x).filter (fun b => b.getD x.1.length false)
  have hne : rs ≠ [] := by
    obtain ⟨r,hr,hb⟩ := exists_marked_row x h
    exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hr,hb⟩ : r ∈ rs)
  have hmem : selected x ∈ rs := by
    change rs.headD [] ∈ rs
    cases he : rs with
    | nil => exact (hne he).elim
    | cons y ys => simp [List.headD]
  have hW := basis_width x _ (List.mem_filter.mp hmem).1
  have hLen : (coordinates x).length = x.1.length := by simp [coordinates,hW]
  refine ⟨hLen, ?_⟩
  have hLast : rowVec (x.1.length+1) (selected x) (Fin.last x.1.length) = 1 := by
    rw [rowVec_getElem hW]
    have hh := (List.mem_filter.mp hmem).2
    rw [List.getD_eq_getElem _ _ (by rw [hW]; omega)] at hh
    simp only [Fin.val_last]
    rw [hh,bitValue_true]
  have hu : rowVec (x.1.length+1) (selected x) ∈ equations _ (augmented x) := by
    rw [← basisProgram_span _ _ (augmented_width x)]
    exact subset_span ⟨_,(List.mem_filter.mp hmem).1,rfl⟩
  have he : (fun i : Fin x.1.length => rowVec (x.1.length+1) (selected x) i.castSucc) =
      rowVec x.1.length (coordinates x) := by
    funext i
    rw [rowVec_getElem hW, rowVec_getElem hLen]
    simp only [coordinates,List.getElem_take,Fin.val_castSucc]
  exact he ▸ (kernel_iff x _ hLast).mp hu

theorem linearAnswer_as_sum (basis : List Row) (m : ℕ)
    (hBasis : ∀ b ∈ basis, b.length = m) (x : V basis.length) :
    linearAnswer basis m x = ∑ i, x i • rowFamily m basis i := by
  funext j
  change rowVec basis.length (slot basis j.val) ⬝ᵥ x = _
  rw [dotProduct,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [rowVec_getElem (by simp [slot]) i]
  have hbi : (basis.get i).length = m := hBasis _ (List.get_mem ..)
  have hji : j.val < (basis.get i).length := hbi.symm ▸ j.isLt
  simp only [slot,List.getElem_map,rowFamily,Pi.smul_apply,smul_eq_mul]
  rw [rowVec_getElem hbi j]
  change bitValue ((basis.get i).getD j.val false) * x i = x i * bitValue ((basis.get i)[j.val]'hji)
  rw [List.getD_eq_getElem _ _ hji]
  exact mul_comm _ _

theorem linearAnswer_injective (basis : List Row) (m : ℕ)
    (hBasis : ∀ b ∈ basis, b.length = m)
    (hInd : LinearIndependent F₂ (rowFamily m basis)) :
    Function.Injective (linearAnswer basis m) := by
  intro a b h
  have hz : ∑ i, (a-b) i • rowFamily m basis i = 0 := by
    rw [← linearAnswer_as_sum basis m hBasis, map_sub, h, sub_self]
  funext i
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hInd (a-b) hz i)

/-- Apply the same coordinate decoder to every honest dual-basis
answer, retaining the outer order of those coefficient coordinates. -/
def honestCoordinateRows (p : List Row × List Row) : List Row :=
  p.2.map (fun a => coordinates (p.1,a))

theorem honestCoordinateRows_polytime :
    ComputableInPolyTime honestCoordinateRows (encPair eRows eRows) eRows := by
  let e := encPair eRows eRows
  have h := (fst eRows eRows).comp (fst e encBits)
  exact mapWithInput (snd eRows eRows) (coordinates_polytime.comp (h.prod (snd e encBits)))

theorem honestCoordinateRows_correct (basis answers : List Row) (j : Fin answers.length)
    (h : rowVec (answers.get j).length (answers.get j) ∈
      LinearMap.range (linearAnswer basis (answers.get j).length)) :
    let a := (honestCoordinateRows (basis,answers)).get
      (Fin.cast (by simp [honestCoordinateRows]) j)
    a.length = basis.length ∧
      linearAnswer basis (answers.get j).length (rowVec basis.length a) =
        rowVec (answers.get j).length (answers.get j) := by
  simp only [honestCoordinateRows, List.get_eq_getElem, List.getElem_map]
  exact coordinates_exact (basis,answers.get j) h


end HaltingLCS.NativeLegalCoordinates

#print axioms HaltingLCS.NativeLegalCoordinates.coordinates_polytime
#print axioms HaltingLCS.NativeLegalCoordinates.coordinates_exact

#print axioms HaltingLCS.NativeLegalCoordinates.linearAnswer_injective
#print axioms HaltingLCS.NativeLegalCoordinates.honestCoordinateRows_correct
