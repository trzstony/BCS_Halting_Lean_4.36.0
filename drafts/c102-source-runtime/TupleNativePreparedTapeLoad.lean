module

public import Papers.LowTotalDegree.TupleNativePreparedRun
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Tape
import Mathlib.Tactic

/-! Load any occupied tape word and place its head at an arbitrary public unary
offset. This is an ordinary binary polynomial-time preparer, not an initialization
assumption about the later interpreter's physical work tape. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing Turing.MultiTapeTM Cslib.Turing

variable {Sym : Type}

def nativePreparedTapeLoad (p : List Sym × ℕ) : BiTape Sym :=
  BiTape.moveRight^[p.2] (BiTape.mk₁ p.1)

theorem nativePreparedTapeLoad_repr (l : List Sym) (n : ℕ) :
    (nativePreparedTapeLoad (l,n)).Represents
      (fun z : ℤ => if 0 ≤ z then l[z.toNat]? else none) n := by
  intro z
  induction n generalizing z with
  | zero =>
      simpa only [nativePreparedTapeLoad, Function.iterate_zero_apply, Nat.cast_zero,
        zero_add] using BiTape.read_mk₁ l z
  | succ n ih =>
      change (BiTape.moveRight^[n + 1] (BiTape.mk₁ l)).read z = _
      change ∀ z, (BiTape.moveRight^[n] (BiTape.mk₁ l)).read z = _ at ih
      rw [Function.iterate_succ_apply', BiTape.read_moveRight, ih]
      simp only [Nat.cast_succ, add_assoc, add_comm z]

def nativePreparedSeekMachine (Sym : Type) : MultiTapeTM 1 Sym Unit :=
  MultiTapeTM.ofTr () (fun _ _ _ =>
    ⟨.zero, fun _ => (none, .pos), none, some ()⟩)

def nativePreparedTapeStart (l : List Sym) : NativePreparedState 1 Sym Unit :=
  (some (),fun _ => BiTape.mk₁ l,[])

private theorem nativePreparedSeekMachine_iterate (l : List Sym) (n : ℕ) :
    (nativePreparedStep (nativePreparedSeekMachine Sym))^[n] (nativePreparedTapeStart l) =
      (some (),fun _ => nativePreparedTapeLoad (l,n),[]) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      have hs : nativePreparedTapeLoad (l,n + 1) = (nativePreparedTapeLoad (l,n)).moveRight :=
        Function.iterate_succ_apply' BiTape.moveRight n _
      rw [hs, nativePreparedStep, nativePreparedRead, nativePreparedSeekMachine]
      simp only [Option.elim_some, MultiTapeTM.tr_ofTr]
      rfl

theorem nativePreparedTapeLoad_polytime [Finite Sym] :
    ComputableInPolyTime (nativePreparedTapeLoad (Sym := Sym))
      (encPair (encList (encFinite Sym)) encUnary) (encBiTape (encFinite Sym)) := by
  let enc := encPair (encList (encFinite Sym)) encUnary
  have ht := (ComputableInPolyTime.biTape_mk₁ (encFinite Sym)).comp
    (ComputableInPolyTime.fst (encList (encFinite Sym)) encUnary)
  have hp : ComputableInPolyTime (fun p : List Sym × ℕ => nativePreparedTapeStart p.1)
      enc nativePreparedEncoding := by
    unfold nativePreparedEncoding
    exact (ComputableInPolyTime.const _).prod
      ((ComputableInPolyTime.pi (fun _ => ht)).prod (ComputableInPolyTime.const _))
  have hrun := (nativePreparedRunClocked_polytime (nativePreparedSeekMachine Sym)).comp
    (hp.prod (ComputableInPolyTime.snd (encList (encFinite Sym)) encUnary))
  have hget : ComputableInPolyTime (fun p : NativePreparedState 1 Sym Unit => p.2.1 0)
      nativePreparedEncoding (encBiTape (encFinite Sym)) := by
    unfold nativePreparedEncoding
    fun_prop
  apply (hget.comp hrun).of_enc_eq
  intro p
  change _ = encBiTape (encFinite Sym)
    (((nativePreparedStep (nativePreparedSeekMachine Sym))^[p.2]
      (nativePreparedTapeStart p.1)).2.1 0)
  rw [nativePreparedSeekMachine_iterate]

end Papers.LowTotalDegree.Tuple
