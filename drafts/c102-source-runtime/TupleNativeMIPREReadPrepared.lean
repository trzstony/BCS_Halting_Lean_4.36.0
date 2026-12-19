module

public import Papers.LowTotalDegree.TupleNativeMIPREReturnRead
public import Papers.LowTotalDegree.TupleNativeMIPREFinalUnique
import Mathlib.Tactic

/-! Recover the actual interpreter's complete serialized return word in polynomial
time with a unary native clock. Searching all bounded execution times cannot
select the wrong value: the original final-entry control occurs at most once. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing Turing.MultiTapeTM MIPRE.TM.Interp MIPRE.Cost

noncomputable def nativeMIPREPreparedFinalTime (p : NativeMIPREPrepared × ℕ) : Option ℕ :=
  (List.range (p.2 + 1)).find?
    (fun n => decide ((nativeMIPREPreparedRun (p.1,n)).1 = at_ .final 0))

theorem nativeMIPREPreparedFinalTime_polytime :
    ComputableInPolyTime nativeMIPREPreparedFinalTime (encPair nativePreparedEncoding encUnary)
      (encOption encUnary) := by
  let enc := encPair (nativePreparedEncoding (k := 13) (Sym := NativeLegacyCell Sym) (Q := Ctl))
    encUnary
  have hclock : ComputableInPolyTime (fun p : NativeMIPREPrepared × ℕ => List.range (p.2 + 1))
      enc (encList encUnary) := by unfold enc; fun_prop
  have harg : ComputableInPolyTime (fun p : (NativeMIPREPrepared × ℕ) × ℕ => (p.1.1,p.2))
      (encPair enc encUnary) enc := by unfold enc; fun_prop
  have hs : ComputableInPolyTime (fun p : NativeMIPREPrepared => p.1) nativePreparedEncoding
      (encFinite (Option Ctl)) := by unfold nativePreparedEncoding; fun_prop
  have hcontrol := hs.comp (nativeMIPREPreparedRun_polytime.comp harg)
  have ht : ComputableInPolyTime (fun p : (NativeMIPREPrepared × ℕ) × ℕ =>
      decide ((nativeMIPREPreparedRun (p.1.1,p.2)).1 = at_ .final 0))
      (encPair enc encUnary) encBool :=
    hcontrol.decide_eq' (.const (at_ .final 0))
  exact ComputableInPolyTime.findWithInput
    (test := fun (p : NativeMIPREPrepared × ℕ) n =>
      decide ((nativeMIPREPreparedRun (p.1,n)).1 = at_ .final 0)) hclock ht

noncomputable def nativeMIPREReadPrepared (p : NativeMIPREPrepared × ℕ) : Option (List Bool) :=
  (nativeMIPREPreparedFinalTime p).elim none
    (fun n => nativeMIPREReturnRead (nativeMIPREPreparedRun (p.1,n)))

theorem nativeMIPREReadPrepared_polytime :
    ComputableInPolyTime nativeMIPREReadPrepared (encPair nativePreparedEncoding encUnary)
      (encOption encBits) := by
  unfold nativeMIPREReadPrepared
  exact nativeMIPREPreparedFinalTime_polytime.optionElimWithInput (.const none)
    (nativeMIPREReturnRead_polytime.comp (nativeMIPREPreparedRun_polytime.comp (by
      unfold nativePreparedEncoding
      fun_prop)))

theorem nativeMIPREReadPrepared_exact {inputs : Fin 7 → List Sym}
    {c c' : MIPRE.TM.Interp.Cfg inputs} {p : NativeMIPREPrepared} {out : List Sym}
    (h : NativePreparedRepresents p (nativePackedMultiCfg c out))
    {t clk : ℕ} (ht : t ≤ clk) (hreach : U.configs c t = c')
    (v : Data) (g : List Sym) (hc : CDesc c' (at_ .final 0) ⟨.one :: (S v ++ g), 1⟩) :
    nativeMIPREReadPrepared (p,clk) = some v.toBits := by
  have hstate (n : ℕ) :
      (nativeMIPREPreparedRun (p,n)).1 = (U.configs c n).state :=
    (nativeMIPREPreparedRun_represents inputs c p out n h).state
  have hret : (U.configs c t).state = at_ .final 0 := hreach ▸ hc.1
  have htime : nativeMIPREPreparedFinalTime (p,clk) = some t := by
    rw [nativeMIPREPreparedFinalTime, List.find?_range_eq_some]
    refine ⟨?_, ?_, ?_⟩
    · exact decide_eq_true (by rw [hstate, hret])
    · exact List.mem_range.mpr (by omega)
    · intro j hj
      have hne : (nativeMIPREPreparedRun (p,j)).1 ≠ at_ .final 0 := by
        intro he
        have hje : (U.configs c j).state = at_ .final 0 := (hstate j).symm.trans he
        exact (Nat.ne_of_lt hj) (nativeMIPREFinalEntry_unique hje hret)
      simp only [hne, decide_false, Bool.not_false]
  rw [nativeMIPREReadPrepared, htime, Option.elim_some]
  have hrep := nativeMIPREPreparedRun_represents inputs c p out t h
  rw [hreach] at hrep
  exact nativeMIPREReturnRead_exact hrep v g hc

end Papers.LowTotalDegree.Tuple
