module

public import Papers.LowTotalDegree.TupleNativeWireRows
public import Papers.LowTotalDegree.TupleSourceTapeEncoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import Mathlib.Tactic

/-! Read the source's exact numeric answer-tape address. The blank code is
preserved even when the supplied string is a proper prefix of the tape. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing.MultiTapeTM

def nativeSourceTapeEncoding : (List Bool × ℕ) ↪ List Bool :=
  encPair encBits encUnary

/-- Source tape contains 00 for zero, 01 for one, and 10 for a blank. -/
def nativeSourceTapeBit (p : List Bool × ℕ) : Bool :=
  let cell := p.1[p.2 / 2]?
  if p.2 % 2 = 0 then !cell.isSome else cell.getD false

theorem nativeSourceTapeBit_exact (a : List Bool) (p : ℕ) :
    nativeSourceTapeBit (a,p) = sourceTapeBit a p := by
  unfold nativeSourceTapeBit sourceTapeBit
  dsimp only
  cases a[p / 2]? with
  | none => simp [sourceAnswerCell]
  | some b => cases b <;> simp [sourceAnswerCell]

theorem nativeSourceTapeBit_polytime :
    ComputableInPolyTime nativeSourceTapeBit nativeSourceTapeEncoding encBool := by
  have hw : ComputableInPolyTime (fun p : List Bool × ℕ => p.1)
      nativeSourceTapeEncoding encBits := by unfold nativeSourceTapeEncoding; fun_prop
  have hn : ComputableInPolyTime (fun p : List Bool × ℕ => p.2)
      nativeSourceTapeEncoding encUnary := by unfold nativeSourceTapeEncoding; fun_prop
  have hdm := ComputableInPolyTime.unary_divMod.comp
    (hn.prod (ComputableInPolyTime.const 2))
  have hz : ComputableInPolyTime (fun p : List Bool × ℕ => p.2 % 2 == 0)
      nativeSourceTapeEncoding encBool := hdm.snd'.beq (ComputableInPolyTime.const 0)
  have hc : ComputableInPolyTime (fun p : List Bool × ℕ => p.1[p.2 / 2]?)
      nativeSourceTapeEncoding (encOption encBool) :=
    ComputableInPolyTime.bitsGetElem? hw hdm.fst'
  have h := hz.ite (ComputableInPolyTime.bool_not.comp hc.optionIsSome)
    (hc.optionGetDWithInput (ComputableInPolyTime.const false))
  refine h.of_enc_eq (fun p => ?_)
  simp only [nativeSourceTapeBit, Function.comp_apply, beq_eq_decide, decide_eq_true_eq]

/-- The substring of length n has an honest native bound in the unary n.
No exhaustive materialization of the full exponential address space is used. -/
def nativeSourceTapePrefix (p : List Bool × ℕ) : List Bool :=
  (List.range p.2).map (fun i => nativeSourceTapeBit (p.1,i))

theorem nativeSourceTapePrefix_polytime :
    ComputableInPolyTime nativeSourceTapePrefix nativeSourceTapeEncoding encBits := by
  apply ComputableInPolyTime.mapToBitsWithInput (enc := encUnary)
  · unfold nativeSourceTapeEncoding
    fun_prop
  · apply nativeSourceTapeBit_polytime.comp
    unfold nativeSourceTapeEncoding
    fun_prop

theorem nativeSourceTapePrefix_exact (a : List Bool) (n : ℕ) :
    nativeSourceTapePrefix (a,n) = List.ofFn (fun i : Fin n => sourceTapeBit a i.val) := by
  apply List.ext_getElem (by simp [nativeSourceTapePrefix])
  intro i hi hj
  simp [nativeSourceTapePrefix, nativeSourceTapeBit_exact]

theorem nativeSourceTapeBit_address (m T : ℕ) (a : SourceAnswer T) (i : Fin (2 ^ m)) :
    nativeSourceTapeBit (a.val,i.val) = sourceAnswerArray m T a (sourceAddressEquiv m i) := by
  rw [nativeSourceTapeBit_exact, sourceAnswerArray, Equiv.symm_apply_apply]

end Papers.LowTotalDegree.Tuple
