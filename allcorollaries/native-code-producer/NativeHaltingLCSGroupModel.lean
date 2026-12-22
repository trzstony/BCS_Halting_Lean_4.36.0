import NativeHaltingLCSGroupWire
import Papers.LowTotalDegree.BCSHalting.NonhyperlinearRowModel

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace HaltingLCS.NativeHaltingLCSSpecification

open NativeRowSyntax (FinalWord NameWord)
open NativeFinalListGame (decode decodeName)
open Papers.LowTotalDegree.BCSHalting NonhyperlinearWireGroup NonhyperlinearRowModel
open BaseRestrictionGap (U)
open Matrix

noncomputable def markerAssignment {L : List FinalWord} {d : ℕ}
    (S : Positive.LiteralSolution (Decoded L) d) : Letter → U (Fin d)
  | none => -1
  | some n =>
    let v := decodeName ((Encodable.decode (α := NameWord) n).getD default)
    ⟨S.reflection v, by
      have hs : star (S.reflection v) = S.reflection v := (S.hermitian v).eq
      exact ⟨by rw [hs]; exact S.involution v, by rw [hs]; exact S.involution v⟩⟩

private theorem coe_var {L : List FinalWord} {d : ℕ}
    (S : Positive.LiteralSolution (Decoded L) d) (v : NameWord) :
    (markerAssignment S (some (Encodable.encode v)) : Matrix (Fin d) (Fin d) ℂ) =
      S.reflection (decodeName v) := by
  change S.reflection (decodeName ((Encodable.decode (α := NameWord) (Encodable.encode v)).getD default)) = _
  rw [Encodable.encodek, Option.getD_some]

theorem mark_survives_literal (L : List FinalWord) {d : ℕ} (hd : 0 < d)
    (S : Positive.LiteralSolution (Decoded L) d) : marked (groupRows L) ≠ 1 := by
  let f := markerAssignment S
  apply mark_survives _ f
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (-1 : U (Fin d)) * (-1) = 1
    simp
  · intro hj
    let i : Fin d := ⟨0, hd⟩
    have he := congrArg (fun A : U (Fin d) => (A : Matrix (Fin d) (Fin d) ℂ) i i) hj
    norm_num [f, markerAssignment, Unitary.coe_neg, Matrix.one_apply] at he
  · intro r hr v hv
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hr
    simp only [rowVars, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    all_goals apply Subtype.ext
    all_goals change (f _ : Matrix (Fin d) (Fin d) ℂ) * (f _ : Matrix (Fin d) (Fin d) ℂ) = 1
    all_goals simp only [f, toGroupRow, coe_var, S.involution]
  · intro r hr v hv
    change Commute (-1 : U (Fin d)) (f v)
    simp [Commute, SemiconjBy]
  · intro r hr
    obtain ⟨r, hmem, rfl⟩ := List.mem_map.mp hr
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hmem
    let j : Fin (Decoded L).length := ⟨i.val, by simpa only [Decoded, List.length_map] using i.isLt⟩
    apply Subtype.ext
    simpa [f, toGroupRow, coe_var, Decoded, j, decode, OrderedEmitValue.literalNameAt,
      Commute, SemiconjBy] using (S.row_commute j 0 1).eq
  · intro r hr
    obtain ⟨r, hmem, rfl⟩ := List.mem_map.mp hr
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hmem
    let j : Fin (Decoded L).length := ⟨i.val, by simpa only [Decoded, List.length_map] using i.isLt⟩
    apply Subtype.ext
    simpa [f, toGroupRow, coe_var, Decoded, j, decode, OrderedEmitValue.literalNameAt,
      Commute, SemiconjBy] using (S.row_commute j 0 2).eq
  · intro r hr
    obtain ⟨r, hmem, rfl⟩ := List.mem_map.mp hr
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hmem
    let j : Fin (Decoded L).length := ⟨i.val, by simpa only [Decoded, List.length_map] using i.isLt⟩
    apply Subtype.ext
    simpa [f, toGroupRow, coe_var, Decoded, j, decode, OrderedEmitValue.literalNameAt,
      Commute, SemiconjBy] using (S.row_commute j 1 2).eq
  · intro r hr
    obtain ⟨r, hmem, rfl⟩ := List.mem_map.mp hr
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hmem
    let j : Fin (Decoded L).length := ⟨i.val, by simpa only [Decoded, List.length_map] using i.isLt⟩
    apply Subtype.ext
    have hp := S.row_product j
    change (f (some (Encodable.encode (L.get i).1)) : Matrix (Fin d) (Fin d) ℂ) *
      ((f (some (Encodable.encode (L.get i).2.1)) : Matrix (Fin d) (Fin d) ℂ) *
       (f (some (Encodable.encode (L.get i).2.2.1)) : Matrix (Fin d) (Fin d) ℂ)) =
      ((if (L.get i).2.2.2 then f none else 1 : U (Fin d)) : Matrix (Fin d) (Fin d) ℂ)
    simp only [f, coe_var]
    rw [← mul_assoc]
    convert hp using 1
    · simp [Decoded, j, decode, OrderedEmitValue.literalNameAt]
    · simp only [Decoded, j, decode, List.getElem_map]
      cases h : (L.get i).2.2.2 <;>
        simp [markerAssignment, Unitary.coe_neg, ProjectiveLegalRows.signBit]


end HaltingLCS.NativeHaltingLCSSpecification

#print axioms HaltingLCS.NativeHaltingLCSSpecification.mark_survives_literal
