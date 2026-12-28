import NativeRevisionTracialFieldSetup
import NativeCVYLines

/-! The revised minimum-field selection drives the ordinary line inventory:
both CVY dimensions use the same selected modulus and smaller field alphabet.
This invokes the checked generic raw line emitter, not the old fixed-field
manuscriptLineList. -/
namespace HaltingLCS.NativeRevisionTracialLineInventory

open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting CVY Weighted
open NativeCVYLines NativeRevisionTracialFieldSetup
open Tuple ProjectionPCPFieldBitNativeCodec
open Turing.MultiTapeTM ComputableInPolyTime Polynomial

theorem pointBudget_admits (p : ℕ × Bool) :
    2^(Bit.width p.1*manuscriptDim p) ≤ nativeLayoutFieldBudget (manuscriptBudget p.1) := by
  have hw : Bit.width p.1 ≤ manuscriptFieldBits p.1 := Bit.width_le_old p.1
  exact (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hw)).trans
    (manuscriptBudget_admits p)

theorem scalarBudget_admits (p : ℕ × Bool) : 2^Bit.width p.1 ≤ nativeLayoutFieldBudget (manuscriptBudget p.1) :=
  Bit.enumeration_bound p.1

def lineList (p : ℕ × Bool) : List PairCode :=
  (Bit.modulus p.1).elim [] (fun w =>
    ordinaryLines ((manuscriptBudget p.1,Bit.width p.1,manuscriptDim p),w))

section Executable
attribute [local irreducible] Bit.modulus Bit.width manuscriptBudget manuscriptDim ordinaryLines
set_option maxHeartbeats 1200000 in
theorem lineList_polytime :
    ComputableInPolyTime lineList encManuscriptInput (encList pairEncoding) := by
  have hp := fst encManuscriptInput encBits
  have hw := snd encManuscriptInput encBits
  have hn := hp.fst'
  have hB := manuscriptBudget_polytime.comp hn
  have hk := Bit.width_polytime.comp hn
  have hd := manuscriptDim_polytime.comp hp
  exact optionElimWithInput (value := fun p : ℕ × Bool => Bit.modulus p.1)
    (body := fun p w => ordinaryLines ((manuscriptBudget p.1,Bit.width p.1,manuscriptDim p),w))
    (Bit.modulus_polytime.comp (fst encUnary encBool)) (const [])
    (ordinaryLines_polytime.comp ((hB.prod (hk.prod hd)).prod hw))

end Executable

theorem lineList_exact (p : ℕ × Bool) :
    ∃ M : Vector (ZMod 2) (Bit.width p.1+1),
      (Modulus M).Monic ∧ Irreducible (Modulus M) ∧
      (Modulus M).natDegree = Bit.width p.1 ∧
      M.get (Fin.last (Bit.width p.1)) = 1 ∧
      Bit.modulus p.1 = some (residueBoolWord M) ∧
      lineList p = ordinaryLines
        ((manuscriptBudget p.1,Bit.width p.1,manuscriptDim p),residueBoolWord M) := by
  obtain ⟨M,hfind⟩ := NativeFieldMasks.searchModulus_complete_any (Bit.width_pos p.1)
  obtain ⟨hm,hi,hd⟩ := searchBinaryModulus_sound (Bit.width_pos p.1) hfind
  have hLead : M.get (Fin.last (Bit.width p.1)) = 1 := by
    have h := List.mem_of_find?_eq_some hfind
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp h
    exact Vector.getElem_push_eq
  have hCode : Bit.modulus p.1 = some (residueBoolWord M) := by
    rw [Bit.modulus_exact,hfind]
    rfl
  exact ⟨M,hm,hi,hd,hLead,hCode,by simp only [lineList,hCode,Option.elim_some]⟩

end HaltingLCS.NativeRevisionTracialLineInventory
#print axioms HaltingLCS.NativeRevisionTracialLineInventory.lineList_polytime
#print axioms HaltingLCS.NativeRevisionTracialLineInventory.lineList_exact
