module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeGrid
public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeModulus
import Mathlib.Tactic

/-! The actual native field enumerator visits coefficient words in the
same numeric order as the mathematical chosen field label. Dropping the
first slots implements the exact forced-node exclusion. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitNativeFieldOrder

open Papers.LowTotalDegree.Tuple
open ProjectionPCPFieldBitChosenField ProjectionPCPFieldBitNativeModulus
open ProjectionPCPFieldBitNativeCodec ProjectionPCPFieldBitNativeFieldLabel
open ProjectionPCPFieldBitNativeGrid

def encodedFieldWord {k : ℕ} (m : Vector (ZMod 2) (k + 1)) (hm : (Modulus m).Monic)
    (hd : (Modulus m).natDegree = k) : AdjoinRoot (Modulus m) ↪ List Bool :=
  ⟨fun x => residueBoolWord (residueEncode m hm hd x), fun a b he => by
    have hv := residueBoolWord_injective k he
    simpa only [residueDecode_encode] using congrArg (residueDecode m) hv⟩

theorem chosenFieldWords_order {n : ℕ} (hn : 2 < n)
    (m : Vector (ZMod 2) (fieldBits n + 1))
    (hm : (Modulus m).Monic) (hd : (Modulus m).natDegree = fieldBits n) :
    chosenFieldWords n =
      List.ofFn (fun j => encodedFieldWord m hm hd ((fieldLabel m hm hd).symm j)) := by
  unfold chosenFieldWords nativeBoundedEnumeration
  rw [nativeBoundedWidth_exact (chosenFieldWords_bound hn), Cslib.BitString.enumList_eq_ofFn]
  apply congrArg List.ofFn
  funext i
  rw [← Cslib.BitString.lowBits_eq_ofFn_equivFin_symm]
  exact label_word_exact m hm hd i

theorem chosenFieldWords_drop_mem {n : ℕ} (hn : 2 < n) (l : ℕ)
    (m : Vector (ZMod 2) (fieldBits n + 1))
    (hm : (Modulus m).Monic) (hd : (Modulus m).natDegree = fieldBits n) (w : List Bool) :
    w ∈ (chosenFieldWords n).drop l ↔
      ∃ a : AdjoinRoot (Modulus m), l ≤ (fieldLabel m hm hd a).val ∧
        encodedFieldWord m hm hd a = w := by
  rw [chosenFieldWords_order hn m hm hd]
  constructor
  · intro hw
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hw
    have hi' : i < 2 ^ fieldBits n - l := by simpa using hi
    have hilt : l + i < 2 ^ fieldBits n := by omega
    refine ⟨(fieldLabel m hm hd).symm ⟨l + i, hilt⟩, ?_, ?_⟩
    · rw [Equiv.apply_symm_apply]
      exact Nat.le_add_right _ _
    · simp only [List.getElem_drop, List.getElem_ofFn] at he
      simpa only [Nat.add_comm] using he
  · rintro ⟨a, ha, rfl⟩
    let i := (fieldLabel m hm hd a).val - l
    have hi : i < (List.ofFn (fun j => encodedFieldWord m hm hd
        ((fieldLabel m hm hd).symm j))).length - l := by
      simpa only [List.length_ofFn] using Nat.sub_lt_sub_right ha (fieldLabel m hm hd a).isLt
    apply List.mem_iff_getElem.mpr
    refine ⟨i, by simpa only [List.length_drop] using hi, ?_⟩
    simp only [List.getElem_drop, List.getElem_ofFn]
    have he : l + i = (fieldLabel m hm hd a).val := Nat.add_sub_of_le ha
    have hj : (⟨l + i, by omega⟩ : Fin (2 ^ fieldBits n)) = fieldLabel m hm hd a := Fin.ext he
    rw [hj, Equiv.symm_apply_apply]

end Papers.LowTotalDegree.ProjectionPCPFieldBitNativeFieldOrder
