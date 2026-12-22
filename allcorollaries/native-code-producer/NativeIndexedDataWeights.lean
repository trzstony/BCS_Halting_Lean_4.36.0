import NativeIndexedDataCore
import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace HaltingLCS.NativeGridFeasibility.LiteralWire.IndexedData
open scoped BigOperators

def unnormalized (L : List Row) (x y : ℕ) : ℕ :=
  (((weightList L).filter (fun z => decide (z.1 = x ∧ z.2.1 = y))).map fun z => z.2.2).sum

def totalWeight (L : List Row) : ℕ :=
  ∑ x : Fin (nX L + 1), ∑ y : Fin (nX L + 1), unnormalized L x y

private theorem getRow_fin_local (l : List Row) (i : Fin l.length) : getRow l i = l.get i := by
  simp [getRow, List.getD_eq_getElem?_getD, getElem?_pos l i.val i.isLt]

private lemma filter_single {α : Type} [DecidableEq α] (l : List α) (h : l.Nodup)
    (a : α) (ha : a ∈ l) : l.filter (fun z => decide (z = a)) = [a] := by
  induction l with
  | nil => contradiction
  | cons b l ih =>
    rw [List.nodup_cons] at h
    rcases List.mem_cons.mp ha with he|hm
    · subst b
      have hz : l.filter (fun z => decide (z = a)) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro z hz
        obtain ⟨hl,hz'⟩ := List.mem_filter.mp hz
        exact h.1 ((of_decide_eq_true hz' : z = a) ▸ hl)
      simp [hz]
    · have hba : b ≠ a := fun e => h.1 (e ▸ hm)
      simp [hba,ih h.2 hm]

private theorem weight_formula (L : List Row) (x y : ℕ) :
    unnormalized L x y =
      (((rectangle L.length (bound L)).filter
        (fun z => decide (xTag z.1 = x ∧ yTag z.2 = y))).map fun z =>
          countAt (getRow L z.1) z.2).sum := by
  unfold unnormalized weightList
  rw [List.filter_map, List.map_map]
  rfl

theorem weight_active (L : List Row) {x y : ℕ} (hx : x < L.length) (hy : y < bound L) :
    unnormalized L (xTag x) (yTag y) = countAt (getRow L x) y := by
  rw [weight_formula]
  have he : (fun z : ℕ × ℕ => decide (xTag z.1 = xTag x ∧ yTag z.2 = yTag y)) =
    fun z => decide (z = (x,y)) := by
    funext z
    apply Bool.eq_iff_iff.mpr
    simp [xTag_injective.eq_iff,yTag_injective.eq_iff,Prod.ext_iff]
  rw [he,filter_single _ (rectangle_nodup ..) _ ((mem_rectangle ..).mpr ⟨hx,hy⟩)]
  simp

theorem weight_vanish (L : List Row) (x y : ℕ)
    (h : ¬ (∃ i < L.length, ∃ j < bound L, xTag i = x ∧ yTag j = y)) :
    unnormalized L x y = 0 := by
  rw [weight_formula]
  have hz : (rectangle L.length (bound L)).filter
      (fun z => decide (xTag z.1 = x ∧ yTag z.2 = y)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro z hz
    obtain ⟨hh,he⟩ := List.mem_filter.mp hz
    have hh' := (mem_rectangle ..).mp hh
    exact h ⟨z.1,hh'.1,z.2,hh'.2,of_decide_eq_true he⟩
  simp only [hz,List.map_nil,List.sum_nil]

def xEmb (L : List Row) : Fin L.length ↪ Fin (nX L + 1) where
  toFun i := ⟨xTag i,by
    have h := le_max_left L.length (bound L)
    have hi := i.isLt
    simp only [nX,xTag]; omega⟩
  inj' i j h := Fin.ext (xTag_injective (congrArg Fin.val h))

def yEmb (L : List Row) : Fin (bound L) ↪ Fin (nX L + 1) where
  toFun j := ⟨yTag j,by
    have h := le_max_right L.length (bound L)
    have hj := j.isLt
    simp only [nX,yTag]; omega⟩
  inj' i j h := Fin.ext (yTag_injective (congrArg Fin.val h))

theorem outside_vanish (L : List Row) (u v : Fin (nX L + 1))
    (h : u ∉ Set.range (xEmb L) ∨ v ∉ Set.range (yEmb L)) :
    unnormalized L u v = 0 := by
  apply weight_vanish
  rintro ⟨i,hi,j,hj,hx,hy⟩
  exact h.elim (fun hh => hh ⟨⟨i,hi⟩,Fin.ext hx⟩)
    (fun hh => hh ⟨⟨j,hj⟩,Fin.ext hy⟩)

theorem total_weight (L : List Row) :
    totalWeight L = 3*L.length := by
  have hx (y : Fin (nX L + 1)) :
      (∑ x : Fin (nX L + 1), unnormalized L x y) =
      ∑ x : Fin L.length, unnormalized L (xEmb L x) y := by
    rw [← Finset.sum_map Finset.univ (xEmb L) (fun z => unnormalized L z y)]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro z _ hz
    apply outside_vanish L z y
    exact .inl (fun ⟨i,hi⟩ => hz (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩))
  have hy (x : Fin L.length) :
      (∑ y : Fin (nX L + 1), unnormalized L (xEmb L x) y) =
      ∑ y : Fin (bound L), unnormalized L (xEmb L x) (yEmb L y) := by
    rw [← Finset.sum_map Finset.univ (yEmb L) (fun z => unnormalized L (xEmb L x) z)]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro z _ hz
    apply outside_vanish L (xEmb L x) z
    exact .inr (fun ⟨i,hi⟩ => hz (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩))
  unfold totalWeight
  rw [Finset.sum_comm]
  simp_rw [hx]
  rw [Finset.sum_comm]
  simp_rw [hy]
  have hsum (i : Fin L.length) : (∑ y : Fin (bound L),
      unnormalized L (xEmb L i) (yEmb L y)) = 3 := by
    have hw (y : Fin (bound L)) :
        unnormalized L (xEmb L i) (yEmb L y) = countAt (getRow L i) y :=
      weight_active L i.isLt y.isLt
    simp_rw [hw]
    have le : maxRow (getRow L i) < bound L := by
      rw [getRow_fin_local]
      exact bound_row (List.get_mem _ _)
    have hz (n : ℕ) (h : n < bound L) :
        (∑ y : Fin (bound L), indicator n y) = 1 := by
      rw [Finset.sum_eq_single (⟨n,h⟩ : Fin (bound L))]
      · simp [indicator]
      · intro y _ hy
        have hh : n ≠ y.val := fun he => hy (Fin.ext he.symm)
        simp [indicator,hh]
      · simp
    simp only [countAt,Finset.sum_add_distrib]
    rw [hz _ (by unfold maxRow at le; omega),
      hz _ (by unfold maxRow at le; omega),
      hz _ (by unfold maxRow at le; omega)]
  simp [hsum,Nat.mul_comm]

end HaltingLCS.NativeGridFeasibility.LiteralWire.IndexedData

#print axioms HaltingLCS.NativeGridFeasibility.LiteralWire.IndexedData.total_weight
