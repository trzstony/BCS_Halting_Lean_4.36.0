module

public import Papers.LowTotalDegree.TupleNativeWireRows
import Mathlib.Tactic

/-! Native field operations on the flat verifier's coefficient rows.
This is exactly the counted low-first Horner expression, without a table. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing.MultiTapeTM

abbrev NativeHornerInput := (List Bool × List Bool) × List (List Bool)

def nativeHornerEncoding : NativeHornerInput ↪ List Bool :=
  encPair (encPair encBits encBits) (encList encBits)

/-- Original add and multiply order, holding the modulus and evaluation point fixed. -/
def nativeHornerStep (params : List Bool × List Bool) (acc coef : List Bool) : List Bool :=
  nativeResidueAddition (coef,nativeBinaryFieldMul (params.1,params.2,acc))

theorem nativeHornerStep_polytime :
    ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        nativeHornerStep p.1.1 p.1.2 p.2)
      (encPair (encPair (encPair encBits encBits) encBits) encBits) encBits := by
  have hin : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool => (p.1.1.1,p.1.1.2,p.1.2))
      (encPair (encPair (encPair encBits encBits) encBits) encBits) nativeMulEncoding := by
    unfold nativeMulEncoding
    fun_prop
  have hcoef := ComputableInPolyTime.snd (encPair (encPair encBits encBits) encBits) encBits
  exact ComputableInPolyTime.bitsZipWithInput Bool.xor hcoef
    (nativeBinaryFieldMul_polytime.comp hin)

theorem nativeHornerStep_length_le (params : List Bool × List Bool) (acc coef : List Bool) :
    (nativeHornerStep params acc coef).length ≤ params.2.length := by
  simp [nativeHornerStep, nativeResidueAddition, nativeBinaryFieldMul, List.length_zipWith]

/-- Fold over actual low-first coefficient rows using the same multiply/add
recursion, preserving the leading zero coefficients. -/
def nativeWireHorner (p : NativeHornerInput) : List Bool :=
  p.2.reverse.foldl (nativeHornerStep p.1) (List.replicate p.1.2.length false)

private theorem nativeHorner_fold_length (params : List Bool × List Bool) (rows : List (List Bool))
    (acc : List Bool) (ha : acc.length ≤ params.2.length) :
    (rows.foldl (nativeHornerStep params) acc).length ≤ params.2.length := by
  induction rows generalizing acc with
  | nil => exact ha
  | cons a rows ih => exact ih (nativeHornerStep params acc a) (nativeHornerStep_length_le _ _ _)

theorem nativeWireHorner_polytime :
    ComputableInPolyTime nativeWireHorner nativeHornerEncoding encBits := by
  have hp : ComputableInPolyTime (fun p : NativeHornerInput => p.1)
      nativeHornerEncoding (encPair encBits encBits) := by unfold nativeHornerEncoding; fun_prop
  have hr : ComputableInPolyTime (fun p : NativeHornerInput => p.2.reverse)
      nativeHornerEncoding (encList encBits) := by unfold nativeHornerEncoding; fun_prop
  have hx : ComputableInPolyTime (fun p : NativeHornerInput => p.1.2)
      nativeHornerEncoding encBits := by unfold nativeHornerEncoding; fun_prop
  have hzero : ComputableInPolyTime (fun p : NativeHornerInput => List.replicate p.1.2.length false)
      nativeHornerEncoding encBits := (ComputableInPolyTime.bitsReplicate false).comp (by
    unfold nativeHornerEncoding
    fun_prop)
  have hb : PolyBounded (fun p => (nativeHornerEncoding p).length)
      (fun p => p.1.2.length) := by simpa only [encBits_apply] using hx.polyBounded_length
  exact ComputableInPolyTime.foldlWith (step := nativeHornerStep) hp hr hzero
    nativeHornerStep_polytime hb
    (fun p i _ => by
      simpa only [encBits_apply] using
        nativeHorner_fold_length p.1 (p.2.reverse.take i)
          (List.replicate p.1.2.length false) (by simp))

theorem nativeWireHorner_counted {h s n : ℕ} (modulus : Vector (ZMod 2) (fieldExponent h s + 1))
    (hm : searchBinaryModulus (fieldExponent h s) = some modulus)
    (x : BinaryVerifierSymbol h s) (c : Fin n → BinaryVerifierSymbol h s) :
    let _ := searchedExecutableBinaryField h s modulus hm
    nativeWireHorner ((residueBoolWord modulus,residueBoolWord x),
      List.ofFn (fun i => residueBoolWord (c i))) =
      residueBoolWord (chargedFieldExpr modulus (wireHorner x n c)).1 := by
  let _ := searchedExecutableBinaryField h s modulus hm
  have hx : (residueBoolWord x).length = fieldExponent h s := by simp [residueBoolWord]
  unfold nativeWireHorner
  simp only [List.foldl_reverse, hx]
  induction n with
  | zero =>
    rw [List.ofFn_zero, List.foldr_nil, wireHorner, chargedFieldExpr,
      nativeBinaryZero_eq_residueBoolWord]
    rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.foldr_cons, ih, wireHorner, nativeHornerStep]
    dsimp only
    rw [nativeBinaryFieldMul_counted, nativeResidueAddition_exact]
    rfl

end Papers.LowTotalDegree.Tuple
