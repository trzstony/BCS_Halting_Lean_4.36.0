import HaltingLCSSupportedWord

/-! Restrict a shared two-register finite witness from the previous
compiler to each of the new exact supported word gadgets. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace HaltingLCS.LocalWord

open Finset
open Papers.LowTotalDegree.BCSHalting
open BaseSlofstraCompiler BaseSlofstraForward
open scoped BigOperators

variable {I J K R : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
variable [Ring R] [StarRing R]
variable {rels : K → List J} {k : K} {w : List I} {f : I → J}
variable (h : w.map f = rels k)

include h in
private theorem word_length_eq : w.length = (rels k).length := by
  rw [← h, List.length_map]

private theorem word_get_eq (i : Fin w.length) :
    (rels k).get (Fin.cast (word_length_eq h) i) = f (w.get i) := by
  have hi : i.val < (rels k).length := (word_length_eq h) ▸ i.isLt
  have he := congrArg (fun l : List J => l[i.val]?) h
  simpa [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem i.isLt,
    List.get_eq_getElem] using he.symm

/-- No old marker name is used when restricting a homogeneous word. -/
def toOldVar : Var I w.length → HaltingLinearCompiler.Var J K rels
  | .x i => .x (f i)
  | .y i => .y (f i)
  | .b i j => .b (f i) (f j)
  | .s => .s
  | .d b => .d b
  | .z i => .z (f i)
  | .mid b i => .mid k b (Fin.cast (congrArg (· + 1) (word_length_eq h)) i.val)

theorem toOld_position (b : Bool) (i : Fin (w.length + 1)) :
    toOldVar h (atPosition w.length b i) =
      HaltingLinearCompiler.midVar rels k b
        (Fin.cast (congrArg (· + 1) (word_length_eq h)) i) := by
  have hl := word_length_eq h
  have hi := i.isLt
  by_cases hh : 0 < i.val ∧ i.val < w.length
  · have h0 : i.val ≠ 0 := by omega
    have hn : i.val ≠ (rels k).length := by omega
    simp [atPosition, hh, HaltingLinearCompiler.midVar, h0, hn, toOldVar]
  · have hd : i.val = 0 ∨ i.val = (rels k).length := by omega
    rw [atPosition, dif_neg hh, HaltingLinearCompiler.midVar]
    change HaltingLinearCompiler.Var.d b =
      if i.val = 0 ∨ i.val = (rels k).length then .d b else _
    rw [ite_eq_left hd]

def toOldConj (c : ConjIdx I w.length) : HaltingLinearCompiler.ConjIdx rels :=
  match c with
  | .inl i => .inl (f i)
  | .inr (.inl (i, b)) => .inr (.inl (f i, b))
  | .inr (.inr (b, i)) => .inr (.inr (.inl ⟨k, b, Fin.cast (word_length_eq h) i⟩))

theorem toOld_conjugacy (j : J) (c : ConjIdx I w.length) :
    let C := conditions w c
    HaltingLinearCompiler.conjugacy rels j (toOldConj h c) =
      ⟨toOldVar h C.conjugator, toOldVar h C.source, toOldVar h C.target⟩ := by
  rcases c with (i | ⟨i,b⟩ | ⟨b,i⟩)
  · rfl
  · cases b <;> rfl
  · dsimp only [conditions, toOldConj, HaltingLinearCompiler.conjugacy]
    rw [word_get_eq h, toOld_position h, toOld_position h]
    rfl

variable {j : J} (A : Solution (HaltingLinearCompiler.rowLayout rels j) R)

/-- Pull a local core out of the simultaneous old witness. In each row,
the three distinct constructor names are kept; unused letters and the
old marker constraint are absent. -/
def localCoreSolution : Solution (coreRows w) R where
  val v := A.val (toOldVar h v)
  reflects v := A.reflects (toOldVar h v)
  rowCommute r u hu v hv := by
    have hm (z : Var I w.length) (hz : z ∈ (coreRows w).support r) :
        toOldVar h z ∈ (HaltingLinearCompiler.rowLayout rels j).support (.inl (f r.1, f r.2)) := by
      simp only [coreRows, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> simp [toOldVar, HaltingLinearCompiler.rowLayout]
    exact A.rowCommute (.inl (f r.1, f r.2)) _ (hm u hu) _ (hm v hv)
  rowProduct r := by
    let l : List (Var I w.length) := [.x r.1, .y r.2, .b r.1 r.2]
    let l' : List (HaltingLinearCompiler.Var J K rels) :=
      [.x (f r.1), .y (f r.2), .b (f r.1) (f r.2)]
    have hh := A.rowProduct (.inl (f r.1, f r.2))
    change l'.toFinset.noncommProd A.val _ = 1 at hh
    change l.toFinset.noncommProd (fun v => A.val (toOldVar h v)) _ = 1
    rw [Finset.noncommProd_toFinset l _ _ (by simp [l])]
    rw [Finset.noncommProd_toFinset l' _ _ (by simp [l'])] at hh
    exact hh

theorem localCore_conditions (H : ∀ c, (HaltingLinearCompiler.conjugacy rels j c).Holds A.val)
    (c : ConjIdx I w.length) : (conditions w c).Holds (localCoreSolution h A).val := by
  have he := H (toOldConj h c)
  rw [toOld_conjugacy h j c] at he
  exact he

end HaltingLCS.LocalWord
