import NativePartialNodes
import Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelSampler
import Mathlib.Data.List.OfFn

/-! Exact ordered native node payloads for the two-dimensional block of
coordinates, including every substituted-grid occurrence. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

namespace HaltingLCS.NativePartialNodes

open Papers.LowTotalDegree.BCSHalting
open HaltingLCSKernelSampler (Pt PartialSlot partialPoints tagged)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {h m : ℕ}

def encodePoint (code : F → FieldWord) {d : ℕ} (p : Pt F d) : Point :=
  List.ofFn (code ∘ p)

def fromPartial (code : F → FieldWord) (e : Fin h → F) (gammaX : F)
    (gamma : Fin (m+1) → F) (i j : Pt F m) : NodeInput :=
  (code 0,code gammaX,List.ofFn (code ∘ gamma),List.ofFn (code ∘ e),encodePoint code i,encodePoint code j)

theorem tagged_exact (code : F → FieldWord) (a : F) (i j : Pt F m) :
    encodePoint code (tagged a i j) = wireTag (code a) (encodePoint code i) (encodePoint code j) := by
  unfold encodePoint tagged wireTag
  rw [show (code ∘ Fin.cons a (Fin.addCases i j)) =
    Fin.cons (code a) (code ∘ Fin.addCases i j) by
    funext k
    exact Fin.cases rfl (fun _ => rfl) k, List.ofFn_cons, List.ofFn_add]
  simp only [Function.comp_def, Fin.addCases_right]
  have hleft (t : Fin m) : Fin.addCases i j (t.castLE (Nat.le_add_right m m)) = i t :=
    Fin.addCases_left t
  simp only [hleft]

theorem update_exact (code : F → FieldWord) (j : Pt F m) (t : Fin m) (a : F) :
    encodePoint code (Function.update j t a) = overwrite (encodePoint code j) t.val (code a) := by
  have hl : t.val < (encodePoint code j).length := by simp [encodePoint]
  have hh : overwrite (encodePoint code j) t.val (code a) =
      (encodePoint code j).set t.val (code a) := by
    simp [overwrite, List.set_eq_take_append_cons_drop, hl]
  rw [hh]
  apply List.ext_getElem (by simp [encodePoint])
  intro k h₁ h₂
  have hk : k < m := by simpa [encodePoint] using h₁
  by_cases he : k = t.val
  · subst k
    simp [encodePoint]
  · have hn : (⟨k,hk⟩ : Fin m) ≠ t := fun hx => he (congrArg Fin.val hx)
    simp [encodePoint, Ne.symm he, Function.update_of_ne hn]

def slots (h m : ℕ) : List (PartialSlot (Fin h) m) :=
  [.inl ()] ++ List.ofFn (fun t : Fin (m+1) => .inr (.inl t)) ++
    (List.range m).attach.flatMap (fun t =>
      List.ofFn (fun a : Fin h => .inr (.inr (⟨t.val,List.mem_range.mp t.property⟩,a))))

theorem nodes_exact (code : F → FieldWord) (e : Fin h → F) (gammaX : F)
    (gamma : Fin (m+1) → F) (i j : Pt F m) :
    nodes (fromPartial code e gammaX gamma i j) =
      (slots h m).map (fun s => encodePoint code (partialPoints e gammaX gamma i j s)) := by
  unfold nodes slots
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_ofFn,
    List.map_flatMap, Function.comp_def]
  have hzero : zeroRow (fromPartial code e gammaX gamma i j) = encodePoint code (0 : Pt F m) := by
    simp [zeroRow, fromPartial, encodePoint, List.map_ofFn, Function.comp_def]
  have hx : xNode (fromPartial code e gammaX gamma i j) =
      encodePoint code (partialPoints e gammaX gamma i j (.inl ())) := by
    rw [xNode, hzero]
    exact (tagged_exact code gammaX (0 : Pt F m) j).symm
  have htab : tableNodes (fromPartial code e gammaX gamma i j) =
      List.ofFn (fun t : Fin (m+1) =>
        encodePoint code (partialPoints e gammaX gamma i j (.inr (.inl t)))) := by
    unfold tableNodes fromPartial
    simp only [List.map_ofFn, Function.comp_def, partialPoints, tagged_exact]
  rw [hx, htab]
  congr 1
  simp only [fromPartial, encodePoint, List.length_ofFn]
  conv_lhs => rw [← List.attach_map_subtype_val (List.range m), List.flatMap_map]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro t _
  have ht : t.val < m := List.mem_range.mp t.property
  let v : Fin m := ⟨t.val,ht⟩
  have htag : (List.ofFn (code ∘ gamma)).getD t.val [] = code (gamma v.castSucc) := by
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
    rfl
  change substituteNodes (fromPartial code e gammaX gamma i j) t.val = _
  simp only [substituteNodes, fromPartial, List.map_ofFn, Function.comp_def, partialPoints]
  apply congrArg List.ofFn
  funext a
  change wireTag ((List.ofFn (code ∘ gamma)).getD t.val []) (encodePoint code i)
    (overwrite (encodePoint code j) t.val (code (e a))) =
      encodePoint code (tagged (gamma v.castSucc) i (Function.update j v (e a)))
  rw [htag, tagged_exact, update_exact]

end HaltingLCS.NativePartialNodes

#print axioms HaltingLCS.NativePartialNodes.nodes_polytime
#print axioms HaltingLCS.NativePartialNodes.nodes_exact
