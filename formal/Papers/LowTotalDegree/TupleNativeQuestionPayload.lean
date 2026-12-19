module

public import Papers.LowTotalDegree.TupleNativeDrawSeed
import Mathlib.Tactic

/-! Literal native payload copying for Bob's full point and Alice's
public-layout address slices. No hidden point coordinates are exposed. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing.MultiTapeTM ConditionalProgram Finset

theorem nativeFlattenCoefficientRows {n e : ℕ} (z : Fin n → Vector (ZMod 2) e) :
    (List.ofFn (fun i => residueBoolWord (z i))).flatten =
      nativeBoolPacket (binaryCoefficientPacket z) := by
  simp only [nativeBoolPacket, binaryCoefficientPacket, List.map_ofFn, Function.comp_def]
  rw [List.ofFn_mul]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  let w : Fin (n * e) := ⟨i.val * e + j.val, by
    have h := Nat.mul_le_mul_right e i.isLt
    rw [Nat.succ_mul] at h
    have := j.isLt
    omega⟩
  have hw : w = finProdFinEquiv (i,j) := by
    apply Fin.ext
    change i.val * e + j.val = j.val + e * i.val
    ac_rfl
  change nativeFieldBit ((z i).get j) =
    nativeFieldBit ((z (finProdFinEquiv.symm w).1).get (finProdFinEquiv.symm w).2)
  rw [hw, Equiv.symm_apply_apply]

def nativeBobQuestionPayload (p : List Bool × List (List Bool)) : List Bool := p.1 ++ p.2.flatten

theorem nativeBobQuestionPayload_polytime :
    ComputableInPolyTime nativeBobQuestionPayload (encPair encBits (encList encBits)) encBits :=
  ComputableInPolyTime.bitsAppend (ComputableInPolyTime.fst encBits (encList encBits))
    (ComputableInPolyTime.bitsFlatten (ComputableInPolyTime.snd encBits (encList encBits)))

def nativeAddressBase (m : Fin 5 → ℕ) (i : Fin 5) : ℕ :=
  ∑ j : Fin i.val, m (Fin.castLE i.isLt.le j)

def nativeAddressSlice (p : (ℕ × ℕ) × List (List Bool)) : List (List Bool) :=
  (p.2.drop p.1.1).take p.1.2

theorem nativeAddressSlice_polytime :
    ComputableInPolyTime nativeAddressSlice
      (encPair nativeEnumerationEncoding (encList encBits)) (encList encBits) := by
  unfold nativeAddressSlice nativeEnumerationEncoding
  fun_prop

theorem nativeAddressBase_wire (m : Fin 5 → ℕ) (s : ℕ) (i : Fin 5) (j : Fin (m i)) :
    ((canonicalFiveLayout m s).address i j).val = nativeAddressBase m i + j.val := by
  change (finSigmaFinEquiv ⟨i,j⟩ : ℕ) = _
  exact finSigmaFinEquiv_apply ⟨i,j⟩

theorem nativeAddressSlice_typed (m : Fin 5 → ℕ) (s : ℕ) (i : Fin 5)
    (z : Fin (wireCount m s) → BinaryVerifierSymbol (wireCount m s) s) :
    nativeAddressSlice ((nativeAddressBase m i,m i),List.ofFn (fun j => residueBoolWord (z j))) =
      List.ofFn (fun j => residueBoolWord (z ((canonicalFiveLayout m s).address i j))) := by
  change nativeAddressSlice _ = (List.ofFn (fun j : Fin (m i) =>
    residueBoolWord (z ((canonicalFiveLayout m s).address i j))))
  by_cases hi : m i = 0
  · simp [nativeAddressSlice, hi]
  have hbound : nativeAddressBase m i + m i ≤ wireCount m s := by
    let j : Fin (m i) := ⟨m i - 1, by omega⟩
    have hj := ((canonicalFiveLayout m s).address i j).isLt
    rw [nativeAddressBase_wire m s i j] at hj
    change nativeAddressBase m i + (m i - 1) < wireCount m s at hj
    omega
  apply List.ext_getElem (by simp [nativeAddressSlice, Nat.le_sub_of_add_le (by omega :
    m i + nativeAddressBase m i ≤ wireCount m s)])
  intro j hj hk
  have hj₀ : j < m i := by simpa using hk
  let j₀ : Fin (m i) := ⟨j,hj₀⟩
  simp only [nativeAddressSlice,List.getElem_take,List.getElem_drop,List.getElem_ofFn]
  apply congrArg (fun x => residueBoolWord (z x))
  apply Fin.ext
  exact (nativeAddressBase_wire m s i j₀).symm

theorem nativeBobQuestionPayload_typed {m : Fin 5 → ℕ} {s k : ℕ}
    (u : BinaryWord (Fin k)) (z : Fin (wireCount m s) → BinaryVerifierSymbol (wireCount m s) s) :
    nativeBobQuestionPayload
      (nativeBoolPacket (List.ofFn u),List.ofFn (fun i => residueBoolWord (z i))) =
      nativeBoolPacket (binaryBobPacket (m := m) (s := s) u z) := by
  simp [nativeBobQuestionPayload, nativeFlattenCoefficientRows, binaryBobPacket]

end Papers.LowTotalDegree.Tuple
