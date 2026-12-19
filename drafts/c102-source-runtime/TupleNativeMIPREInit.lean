module

public import Papers.LowTotalDegree.TupleNativePreparedTapeLoad
public import Papers.LowTotalDegree.TupleNativeMIPREFinalEntry
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import Mathlib.Tactic

/-! Prepare the exact published dispatcher representation for arbitrary
serialized data, rather than the original decision problem's special seven
input tuple. The constructor's program is fixed, and the budget is unary. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing Turing.MultiTapeTM Cslib.Turing
open MIPRE.TM.Interp MIPRE.Cost

def nativeMIPREInitWords (P : Prog) (p : List Bool × ℕ) (j : WT) : List Sym :=
  if j = C then ctrlRepr (.ev P)
  else if j = E then bits p.1 ++ [.sep]
  else if j = BUD then List.replicate p.2 .one
  else []

def nativeMIPREInitDesc (P : Prog) (p : List Bool × ℕ) (j : WT) : TapeSt :=
  let l := nativeMIPREInitWords P p j
  ⟨l,l.length⟩

def nativeMIPREBlankInputs : Fin 7 → List Sym := fun _ => []

def nativeMIPREInitialCfg (P : Prog) (p : List Bool × ℕ) :
    MIPRE.TM.Interp.Cfg nativeMIPREBlankInputs where
  state := at_ .dispatch 0
  inputPos := fun _ => 1
  workTapes := fun j z => if 0 ≤ z then (nativeMIPREInitWords P p j)[z.toNat]? else none
  workTapePos := fun j => (nativeMIPREInitWords P p j).length

theorem nativeMIPREInit_desc (P : Prog) (p : List Bool × ℕ) :
    Desc (nativeMIPREInitialCfg P p) (at_ .dispatch 0) (nativeMIPREInitDesc P p) := by
  refine ⟨rfl, fun j => ⟨?_, ?_, ?_, rfl⟩⟩
  · intro i hi
    simp only [nativeMIPREInitialCfg, nativeMIPREInitDesc, zero_add, Int.natCast_nonneg, ite_true,
      Int.toNat_natCast]
    exact List.getElem?_eq_getElem hi
  · intro z hz
    simp only [nativeMIPREInitialCfg, ite_eq_right (by omega : ¬ 0 ≤ z)]
  · intro z hz
    have hz' : (nativeMIPREInitWords P p j).length ≤ z.toNat := by
      change ((nativeMIPREInitWords P p j).length : ℤ) ≤ z at hz
      omega
    have hz0 : 0 ≤ z := by omega
    simp only [nativeMIPREInitialCfg, ite_eq_left hz0, List.getElem?_eq_none hz']

theorem nativeMIPREInit_rep (P : Prog) (v : Data) (r : ℕ) :
    RepOf (nativeMIPREInitDesc P (v.toBits,r)) ⟨.ev P,[v],[]⟩ r
      (ctrlRepr (.ev P)).length (kontRepr []).length := by
  refine ⟨⟨[], ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp [nativeMIPREInitDesc, nativeMIPREInitWords]
  · simp [nativeMIPREInitDesc, nativeMIPREInitWords, S]
  · rfl
  · exact Nat.le_refl _
  · rfl
  · simp [nativeMIPREInitDesc,nativeMIPREInitWords]

def nativeMIPREInitWork (P : Prog) (p : List Bool × ℕ) (j : WT) :
    BiTape (NativeLegacyCell Sym) :=
  let l := nativeMIPREInitWords P p j
  nativePreparedTapeLoad (l.map NativeLegacyCell.letter,l.length)

def nativeMIPREMarkedBlankTape : BiTape (NativeLegacyCell Sym) :=
  nativePreparedTapeLoad ([.leftBoundary,.rightBoundary],1)

def nativeMIPREInitialPrepared (P : Prog) (p : List Bool × ℕ) : NativeMIPREPrepared :=
  (at_ .dispatch 0,
    (fun j => Fin.addCases (m := 7) (n := 6)
      (fun _ => nativeMIPREMarkedBlankTape) (nativeMIPREInitWork P p) j),[])

private theorem nativeMIPREBlankInputPacked_repr :
    (nativePreparedTapeLoad
        ([NativeLegacyCell.leftBoundary,NativeLegacyCell.rightBoundary],1)).Represents
      (nativeLegacyInputTape ([] : List Sym)) 1 := by
  intro z
  rw [nativePreparedTapeLoad_repr]
  have h : ∀ a : ℤ, (if 0 ≤ a then
        [NativeLegacyCell.leftBoundary,NativeLegacyCell.rightBoundary][a.toNat]?
      else none) = nativeLegacyInputTape ([] : List Sym) a := by
    intro a
    by_cases h0 : a = 0
    · subst a; rfl
    by_cases h1 : a = 1
    · subst a; rfl
    by_cases hpos : 0 ≤ a
    · have hlen : ([NativeLegacyCell.leftBoundary,NativeLegacyCell.rightBoundary]
          : List (NativeLegacyCell Sym)).length ≤ a.toNat := by simp; omega
      simp [nativeLegacyInputTape, h0, h1, hpos, List.getElem?_eq_none hlen]
    · simp [nativeLegacyInputTape, h0, h1, hpos, show ¬ 0 < a by omega]
  simpa only [Nat.cast_one] using h (1 + z)

theorem nativeMIPREInitialPrepared_represents (P : Prog) (p : List Bool × ℕ) :
    NativePreparedRepresents (nativeMIPREInitialPrepared P p)
      (nativePackedMultiCfg (nativeMIPREInitialCfg P p) []) := by
  refine ⟨rfl, rfl, ?_, rfl⟩
  intro j
  have hj : (∃ l : Fin 7, j = Fin.castAdd 6 l) ∨ (∃ l : Fin 6, j = Fin.natAdd 7 l) :=
    Fin.addCases (motive := fun j =>
      (∃ l : Fin 7, j = Fin.castAdd 6 l) ∨ (∃ l : Fin 6, j = Fin.natAdd 7 l))
      (fun l => Or.inl ⟨l, rfl⟩) (fun l => Or.inr ⟨l, rfl⟩) j
  obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := hj
  · simpa only [nativePreparedToFinite, nativeMIPREInitialPrepared, nativePackedMultiCfg,
      Fin.addCases_left, nativeMIPREInitialCfg, nativeMIPREBlankInputs, nativeMIPREMarkedBlankTape,
      Fin.val_one, Nat.cast_one]
      using nativeMIPREBlankInputPacked_repr
  · intro z
    simp only [nativePreparedToFinite, nativeMIPREInitialPrepared, nativePackedMultiCfg,
      Fin.addCases_right, nativeMIPREInitWork, nativeMIPREInitialCfg]
    rw [nativePreparedTapeLoad_repr]
    split
    · rename_i hz
      simp only [hz, ite_true, List.getElem?_map]
    · rename_i hz
      simp only [hz, ite_false, Option.map_none]

private theorem nativeMIPREInitWords_polytime (P : Prog) (j : WT) :
    ComputableInPolyTime (nativeMIPREInitWords P · j) (encPair encBits encUnary)
      (encList (encFinite Sym)) := by
  by_cases hc : j = C
  · simpa only [nativeMIPREInitWords, ite_eq_left hc] using
      (ComputableInPolyTime.const (encIn := encPair encBits encUnary)
        (encOut := encList (encFinite Sym)) (ctrlRepr (.ev P)))
  by_cases he : j = E
  · let enc := encPair encBits encUnary
    have hbit : ComputableInPolyTime (fun b => if b then Sym.one else Sym.zero)
        encBool (encFinite Sym) := ComputableInPolyTime.of_finite _
    have hw := (ComputableInPolyTime.map hbit).comp
      (ComputableInPolyTime.bitsToList.comp (ComputableInPolyTime.fst encBits encUnary))
    have ha := ComputableInPolyTime.listAppend' hw
      (ComputableInPolyTime.const (encIn := enc) [Sym.sep])
    simpa only [nativeMIPREInitWords, ite_eq_right hc, ite_eq_left he, bits, Function.comp_apply]
      using ha
  by_cases hb : j = BUD
  · have h := ComputableInPolyTime.replicate (ComputableInPolyTime.snd encBits encUnary)
      (ComputableInPolyTime.const (encOut := encFinite Sym) Sym.one)
    simpa only [nativeMIPREInitWords, ite_eq_right hc, ite_eq_right he, ite_eq_left hb] using h
  · simpa only [nativeMIPREInitWords, ite_eq_right hc, ite_eq_right he, ite_eq_right hb] using
      (ComputableInPolyTime.const (encIn := encPair encBits encUnary)
        (encOut := encList (encFinite Sym)) [])

theorem nativeMIPREInitWork_polytime (P : Prog) (j : WT) :
    ComputableInPolyTime (nativeMIPREInitWork P · j) (encPair encBits encUnary)
      (encBiTape (encFinite (NativeLegacyCell Sym))) := by
  have hword := nativeMIPREInitWords_polytime P j
  have hletter : ComputableInPolyTime (NativeLegacyCell.letter (Sym := Sym))
      (encFinite Sym) (encFinite (NativeLegacyCell Sym)) := ComputableInPolyTime.of_finite _
  exact nativePreparedTapeLoad_polytime.comp (((ComputableInPolyTime.map hletter).comp hword).prod
    ((ComputableInPolyTime.length_list _).comp hword))

theorem nativeMIPREInitialPrepared_polytime (P : Prog) :
    ComputableInPolyTime (nativeMIPREInitialPrepared P) (encPair encBits encUnary)
      nativePreparedEncoding := by
  let enc := encPair encBits encUnary
  have hw (j : Fin 13) : ComputableInPolyTime
      (fun p : List Bool × ℕ => (nativeMIPREInitialPrepared P p).2.1 j) enc
      (encBiTape (encFinite (NativeLegacyCell Sym))) := by
    have hj : (∃ l : Fin 7, j = Fin.castAdd 6 l) ∨ (∃ l : Fin 6, j = Fin.natAdd 7 l) :=
      Fin.addCases (motive := fun j =>
      (∃ l : Fin 7, j = Fin.castAdd 6 l) ∨ (∃ l : Fin 6, j = Fin.natAdd 7 l))
      (fun l => Or.inl ⟨l, rfl⟩) (fun l => Or.inr ⟨l, rfl⟩) j
    obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := hj
    · simpa only [nativeMIPREInitialPrepared, Fin.addCases_left]
        using (ComputableInPolyTime.const (encIn := enc)
          (encOut := encBiTape (encFinite (NativeLegacyCell Sym))) nativeMIPREMarkedBlankTape)
    · simpa only [nativeMIPREInitialPrepared, Fin.addCases_right]
        using nativeMIPREInitWork_polytime P j
  have h := (ComputableInPolyTime.const (encIn := enc) (encOut := encFinite (Option Ctl))
    (at_ .dispatch 0)).prod ((ComputableInPolyTime.pi hw).prod
      (ComputableInPolyTime.const (encOut := encList (encFinite (NativeLegacyCell Sym))) []))
  exact h.of_enc_eq (fun _ => rfl)

end Papers.LowTotalDegree.Tuple
