import NativeLiteralFiveEmission

set_option maxHeartbeats 700000
set_option maxRecDepth 2200
set_option linter.unusedSimpArgs false

/-! Pointwise exact templates for the native literal five-family words. -/

namespace HaltingLCS.NativeLiteralFiveEmission

open Papers.LowTotalDegree.BCSHalting
open HaltingLCSRootWords HaltingGroupWitness MatrixGroupWords
open HaltingLCSExtendSplits HaltingLCSExtendTable
open HaltingLCS.NativeBasisParametricFive
open HaltingLCS.NativeWordArrays HaltingLCS.NativeWordBasis
open HaltingLCS.NativeCoefficientRows HaltingLCS.NativeCoefficientProduct
open HaltingLCS.NativeBinarySelection
open HaltingLCS.LiteralTests HaltingLCS.DetectingSupport
open Module

noncomputable section
attribute [local irreducible] words

variable (T : Wang.TileSet)
abbrev n := 10 + 2*T.length
abbrev G := TilingGenerator T.length
abbrev e := generatorEquiv T.length

theorem coeffWire_interpret (a : Row) (ha : a.length = (words 16 (n T)).length) :
    coeffWire (interpret (e T) 16 a) = a := by
  simp only [coeffWire, interpret, LinearEquiv.apply_symm_apply]
  apply List.ext_getElem (by simpa using ha.symm)
  intro i hi hi'
  rw [List.getElem_ofFn, rowVec_getElem ha]
  cases (a[i]'hi') <;> rfl

theorem pad_width (k : ℕ) (a : Row) : (pad k a).length = (words 16 k).length := by
  simp [pad, repack]

theorem one16_width (k : ℕ) : (one16 k).length = (words 16 k).length := by
  simp [one16, repack]

theorem pad_exact (a : Row) :
    (interpret (e T) 16 (pad (n T) a) : BinaryAlgebra (G T)) = interpret (e T) 8 a := by
  rw [pad, interpret_repack]
  · rw [chosen_sum, interpret_sum]
  · intro x hx
    have h := (mem_words ..).mp (chosen_wordElement_mem hx)
    exact (mem_words ..).mpr ⟨h.1.trans (by decide : 8 ≤ 16), h.2⟩

theorem one16_exact :
    (interpret (e T) 16 (one16 (n T)) : BinaryAlgebra (G T)) = 1 := by
  rw [one16, interpret_repack]
  · simp [decodeTotal, wordElement, MonoidAlgebra.one_def]
  · intro w hw
    rw [List.mem_singleton.mp hw]
    exact (mem_words ..).mpr ⟨by simp, by simp⟩

variable (r : ℕ) (hr : 4 < r)

def rawWire : HaltingLCSRootWords.Name r hr (BinaryAlgebra (G T)) → WireName := by
  classical
  exact fun
    | .root i j _ a =>
      if h : a ∈ V2 T then .inl (indexWire r i, indexWire r j, coeffWire ⟨a,h⟩)
      else .inl (indexWire r i, indexWire r j, [])
    | .binary g => .inr (tableWire r g)

theorem rawWire_valid (a : Valid (T := T) r hr) :
    rawWire T r hr a.val = nameWire r hr a := by
  rcases a with ⟨a,ha⟩
  cases a with
  | root i j h a =>
    simp only [ValidName] at ha
    simp [rawWire, nameWire, ha]
  | binary g => rfl

theorem wireWord_rawMap (b : Bases T) (s : Trial b r hr) :
    wireWord b r hr s = (word b r hr s).map (Prod.map (rawWire T r hr) id) := by
  rw [← certifiedWord_val b r hr s]
  unfold wireWord
  rw [List.map_map]
  apply List.map_congr_left
  intro a _
  exact Prod.ext (rawWire_valid T r hr a.1).symm rfl

theorem root_wire_row (i j : Index r) (h : Allowed r hr i j) (a : Row)
    (ha : a.length = (words 16 (n T)).length) :
    rawWire T r hr (.root i j h (interpret (e T) 16 a).val) =
      .inl (indexWire r i, indexWire r j, a) := by
  simp only [rawWire, dite_eq_left (interpret (e T) 16 a).property]
  rw [coeffWire_interpret T a ha]

theorem rel_template_exact (a : Row) :
    [root (0,1) (pad (n T) a) false] =
      (relWord (i0 r hr) (i1 r hr) (h01 r hr) (interpret (e T) 8 a).val).map
        (Prod.map (rawWire T r hr) id) := by
  rw [← pad_exact T a]
  simp only [relWord, letter, List.map_cons, List.map_nil, Prod.map_apply, id_eq,
    root_wire_row _ _ _ _ _ _ _ (pad_width _ _), root, i0, i1, indexWire]

theorem table_template_exact (p : TablePattern r) :
    (tableProto p).map (literalTableLetter (n T)) =
      (p.elim (fun q => tableWord q.1 q.2)
        (fun q => idWord q.val.1 q.val.2 q.property)).map (Prod.map (rawWire T r hr) id) := by
  rcases p with ⟨g,h⟩ | q
  · rfl
  · simp only [Sum.elim_inr, idWord, List.map_cons, List.map_nil, Prod.map_apply, id_eq]
    rw [← one16_exact T]
    simp only [root_wire_row _ _ _ _ _ _ _ (one16_width _), tableProto, List.map_cons,
      List.map_nil, literalTableLetter, binary, root, indexWire]
    rfl

theorem comm_template_exact (q : Compat r hr) (a b : Row)
    (ha : a.length = (words 16 (n T)).length) (hb : b.length = (words 16 (n T)).length) :
    literalComm (commProto q) a b =
      (compatibleWord q.val.1.val.1 q.val.1.val.2 q.val.2.val.1 q.val.2.val.2
        q.val.1.property q.val.2.property (interpret (e T) 16 a).val (interpret (e T) 16 b).val).map
        (Prod.map (rawWire T r hr) id) := by
  simp only [compatibleWord, wordComm, relWord, letter, wordInverse, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.append_nil,
    Prod.map_apply, id_eq, Bool.not_false, root_wire_row _ _ _ _ _ _ _ ha,
    root_wire_row _ _ _ _ _ _ _ hb, literalComm, commProto, root]

theorem mul_template_exact (q : Chain r hr) (a b : Row) :
    literalMul (mulProto q) (n T) a b =
      (chainWord q.val.1 q.val.2.1 q.val.2.2 q.property.1 q.property.2.1 q.property.2.2
        (interpret (e T) 8 a).val (interpret (e T) 8 b).val).map (Prod.map (rawWire T r hr) id) := by
  have ha := pad_exact T a
  have hb := pad_exact T b
  have hp := productVector_exact (e T) a b
  unfold chainWord
  simp only [wordComm, relWord, letter, wordInverse, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.append_nil, List.map_cons, List.map_nil,
    Prod.map_apply, id_eq, Bool.not_false]
  rw [← hp, ← ha, ← hb]
  have hw : (productVector (n T,a,b)).length = (words 16 (n T)).length :=
    productVector_length (n T,a,b)
  simp only [root_wire_row _ _ _ _ _ _ _ (pad_width _ _),
    root_wire_row T r hr _ _ _ _ hw, literalMul, literalComm, mulProto, root,
    List.cons_append, List.nil_append]

theorem perm_template_exact (p : Permutations r × Root r hr) (a : Row) :
    literalPerm (permProto p) (n T) a =
      (relabelWord p.1 p.2.val.1 p.2.val.2 p.2.property (interpret (e T) 8 a).val).map
        (Prod.map (rawWire T r hr) id) := by
  have ha := pad_exact T a
  unfold relabelWord
  rw [← ha]
  simp only [List.map_cons, List.map_nil, Prod.map_apply, id_eq,
    root_wire_row _ _ _ _ _ _ _ (pad_width _ _), literalPerm, permProto, root, binary]
  rfl

end
end HaltingLCS.NativeLiteralFiveEmission

#print axioms HaltingLCS.NativeLiteralFiveEmission.wireWord_rawMap
#print axioms HaltingLCS.NativeLiteralFiveEmission.comm_template_exact
#print axioms HaltingLCS.NativeLiteralFiveEmission.mul_template_exact
#print axioms HaltingLCS.NativeLiteralFiveEmission.perm_template_exact

#print axioms HaltingLCS.NativeLiteralFiveEmission.rel_template_exact
#print axioms HaltingLCS.NativeLiteralFiveEmission.table_template_exact
