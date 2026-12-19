module

public import Papers.LowTotalDegree.TupleNativeMIPREFinalEntry
public import Papers.LowTotalDegree.TupleNativePreparedTapeLoad
public import Papers.LowTotalDegree.TupleNativeMIPREGates
import Mathlib.Tactic

/-! Recover the original raw preorder word from the control tape at final entry.
The prefix parser drops only garbage beyond the first complete return value. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing Turing.MultiTapeTM Cslib.Turing
open MIPRE.TM.Interp MIPRE.Cost

private theorem nativePreparedTapeRead_injective {Sym : Type}
    {l r : BiTape Sym} (h : ∀ z, l.read z = r.read z) : l = r := by
  apply BiTape.equivTape.injective
  have hh : (BiTape.equivTape l).head = (BiTape.equivTape r).head := by
    simpa only [← Tape.nth_zero, BiTape.nth_equivTape] using h 0
  have hl : (BiTape.equivTape l).left = (BiTape.equivTape r).left := by
    apply ListBlank.ext
    intro n
    simpa only [← BiTape.nth_equivTape, Tape.nth] using h (Int.negSucc n)
  have hr : (BiTape.equivTape l).right = (BiTape.equivTape r).right := by
    apply ListBlank.ext
    intro n
    simpa only [← BiTape.nth_equivTape, Tape.nth] using h (Int.ofNat (n + 1))
  generalize BiTape.equivTape l = L at *
  generalize BiTape.equivTape r = R at *
  cases L
  cases R
  cases hh
  cases hl
  cases hr
  rfl

def nativeMIPREReturnBit (s : Option (NativeLegacyCell Sym)) : Bool :=
  match s with
  | some (.letter .one) => true
  | _ => false

def nativeMIPREReturnSuffix (t : BiTape (NativeLegacyCell Sym)) : List Bool :=
  (t.head :: t.right.toList).map nativeMIPREReturnBit

def nativeMIPREReturnRead (p : NativeMIPREPrepared) : Option (List Bool) :=
  (nativeSourceTreeSplit (nativeMIPREReturnSuffix (p.2.1 (Fin.natAdd 7 C)))).map Prod.fst

private theorem nativeMIPREReturnSuffix_polytime :
    ComputableInPolyTime nativeMIPREReturnSuffix (encBiTape (encFinite (NativeLegacyCell Sym)))
      encBits := by
  let enc := encFinite (NativeLegacyCell Sym)
  have hs := (ComputableInPolyTime.stackTape_toList enc).comp
    (ComputableInPolyTime.biTape_right enc)
  have hcons := (ComputableInPolyTime.biTape_head enc).cons' hs
  have hf : ComputableInPolyTime nativeMIPREReturnBit (encOption enc) encBool :=
    ComputableInPolyTime.of_finite _
  exact ComputableInPolyTime.listToBits.comp ((ComputableInPolyTime.map hf).comp hcons)

theorem nativeMIPREReturnRead_polytime :
    ComputableInPolyTime nativeMIPREReturnRead nativePreparedEncoding (encOption encBits) := by
  have ht : ComputableInPolyTime (fun p : NativeMIPREPrepared => p.2.1 (Fin.natAdd 7 C))
      nativePreparedEncoding (encBiTape (encFinite (NativeLegacyCell Sym))) := by
    unfold nativePreparedEncoding
    fun_prop
  exact (nativeSourceTreeSplit_polytime.comp (nativeMIPREReturnSuffix_polytime.comp ht)
    ).optionMapWithInput (f := fun _ t => t.1) (by fun_prop)

private theorem nativeMIPRELoadSucc_tail {l : List Sym} (hn : l ≠ []) :
    nativeMIPREReturnSuffix (nativePreparedTapeLoad
      (((Sym.one :: l).map NativeLegacyCell.letter),1)) =
      l.map (fun s => nativeMIPREReturnBit (some (.letter s))) := by
  cases l with
  | nil => contradiction
  | cons s l =>
      simp only [List.map_cons, nativeMIPREReturnSuffix, nativePreparedTapeLoad,
        Function.iterate_one, BiTape.moveRight, BiTape.mk₁, StackTape.mapSome, StackTape.cons]
      simp [StackTape.head, StackTape.tail_toList, List.map_map, Function.comp_def]

theorem nativeMIPREReturnRead_exact {inputs : Fin 7 → List Sym} {c : MIPRE.TM.Interp.Cfg inputs}
    {p : NativeMIPREPrepared} {out : List Sym} (h : NativePreparedRepresents p
      (nativePackedMultiCfg c out)) (v : Data) (g : List Sym)
    (hc : CDesc c (at_ .final 0) ⟨.one :: (S v ++ g), 1⟩) :
    nativeMIPREReturnRead p = some v.toBits := by
  let word := Sym.one :: (S v ++ g)
  have hC : p.2.1 (Fin.natAdd 7 C) =
      nativePreparedTapeLoad ((word.map NativeLegacyCell.letter),1) := by
    apply nativePreparedTapeRead_injective
    intro z
    have hread := h.workTapes (Fin.natAdd 7 C) z
    change (p.2.1 (Fin.natAdd 7 C)).read z =
      (c.workTapes C (c.workTapePos C + z)).map NativeLegacyCell.letter at hread
    rw [hread, hc.2.pos_eq, nativePreparedTapeLoad_repr]
    simp only [Nat.cast_one]
    by_cases hz : 0 ≤ (1 : ℤ) + z
    · have hcast : (((1 : ℤ) + z).toNat : ℤ) = 1 + z := Int.toNat_of_nonneg hz
      rw [ite_eq_left hz, ← hcast, hc.2.read]
      simp only [Int.toNat_natCast, List.getElem?_map]
      rfl
    · rw [ite_eq_right hz, hc.2.before _ (by omega), Option.map_none]
  have hn : S v ++ g ≠ [] := by
    have hp : 0 < (S v).length := by cases v <;> simp [S_cons]
    intro hnil
    have hlen := congrArg List.length hnil
    simp only [List.length_append, List.length_nil] at hlen
    omega
  have hb : (S v).map (fun s => nativeMIPREReturnBit (some (.letter s))) = v.toBits := by
    unfold S bits
    rw [List.map_map]
    calc
      _ = v.toBits.map id := List.map_congr_left (by intro x _; cases x <;> rfl)
      _ = v.toBits := List.map_id _
  unfold nativeMIPREReturnRead
  rw [hC, nativeMIPRELoadSucc_tail hn, List.map_append, hb,
    nativeSourceTreeSplit_mipre, Option.map_some]

end Papers.LowTotalDegree.Tuple
