module

public import Papers.LowTotalDegree.TupleNativeWireHorner
import Mathlib.Tactic

/-! The original right-associated finite sums and products in the factored
field identity, on native lists of coefficient words. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing.MultiTapeTM

abbrev NativeFieldParams := ℕ × List Bool

def nativeFieldParamsEncoding : NativeFieldParams ↪ List Bool := encPair encUnary encBits

abbrev NativeFieldFoldContext := Bool × NativeFieldParams

def nativeFieldFoldContextEncoding : NativeFieldFoldContext ↪ List Bool :=
  encPair encBool nativeFieldParamsEncoding

abbrev NativeFieldFoldInput := NativeFieldFoldContext × List (List Bool)

def nativeFieldFoldEncoding : NativeFieldFoldInput ↪ List Bool :=
  encPair nativeFieldFoldContextEncoding (encList encBits)

/-- Clipping is inert on well-formed operands, and bounds the native
accumulator for malformed words too. Multiplication and add order are unchanged. -/
def nativeFieldFoldStep (p : NativeFieldFoldContext) (acc a : List Bool) : List Bool :=
  ((if p.1 then nativeBinaryFieldMul (p.2.2,a,acc)
    else nativeResidueAddition (a,acc))).take p.2.1

def nativeFieldFoldInit (p : NativeFieldFoldContext) : List Bool :=
  if p.1 then nativeBinaryOne p.2.1 else List.replicate p.2.1 false

def nativeFieldFold (p : NativeFieldFoldInput) : List Bool :=
  p.2.reverse.foldl (nativeFieldFoldStep p.1) (nativeFieldFoldInit p.1)

theorem nativeFieldFoldStep_polytime :
    ComputableInPolyTime (fun p : (NativeFieldFoldContext × List Bool) × List Bool =>
      nativeFieldFoldStep p.1.1 p.1.2 p.2)
      (encPair (encPair nativeFieldFoldContextEncoding encBits) encBits) encBits := by
  let enc := encPair (encPair nativeFieldFoldContextEncoding encBits) encBits
  have ha : ComputableInPolyTime
      (fun p : (NativeFieldFoldContext × List Bool) × List Bool => p.2) enc encBits :=
    ComputableInPolyTime.snd _ _
  have hc : ComputableInPolyTime
      (fun p : (NativeFieldFoldContext × List Bool) × List Bool => p.1.2) enc encBits := by
    unfold enc
    fun_prop
  have hm : ComputableInPolyTime
      (fun p : (NativeFieldFoldContext × List Bool) × List Bool => (p.1.1.2.2,p.2,p.1.2))
      enc nativeMulEncoding := by
    unfold enc nativeFieldFoldContextEncoding nativeFieldParamsEncoding nativeMulEncoding
    fun_prop
  have hb : ComputableInPolyTime
      (fun p : (NativeFieldFoldContext × List Bool) × List Bool => p.1.1.1) enc encBool := by
    unfold enc nativeFieldFoldContextEncoding
    fun_prop
  have he : ComputableInPolyTime
      (fun p : (NativeFieldFoldContext × List Bool) × List Bool => p.1.1.2.1) enc encUnary := by
    unfold enc nativeFieldFoldContextEncoding nativeFieldParamsEncoding
    fun_prop
  exact ComputableInPolyTime.bitsTakeWithInput
    (hb.ite (nativeBinaryFieldMul_polytime.comp hm)
      (ComputableInPolyTime.bitsZipWithInput Bool.xor ha hc)) he

theorem nativeFieldFoldInit_polytime :
    ComputableInPolyTime nativeFieldFoldInit nativeFieldFoldContextEncoding encBits := by
  have hb := ComputableInPolyTime.fst encBool nativeFieldParamsEncoding
  have he : ComputableInPolyTime (fun p : NativeFieldFoldContext => p.2.1)
      nativeFieldFoldContextEncoding encUnary := by
    unfold nativeFieldFoldContextEncoding nativeFieldParamsEncoding
    fun_prop
  exact hb.ite (nativeBinaryOne_polytime.comp he)
    ((ComputableInPolyTime.bitsReplicate false).comp he)

private theorem nativeFieldFold_length_le (p : NativeFieldFoldContext)
    (rows : List (List Bool)) (acc : List Bool) (hm : acc.length ≤ p.2.1) :
    (rows.foldl (nativeFieldFoldStep p) acc).length ≤ p.2.1 := by
  induction rows generalizing acc with
  | nil => exact hm
  | cons a rows ih =>
    apply ih
    simp [nativeFieldFoldStep]

theorem nativeFieldFold_polytime :
    ComputableInPolyTime nativeFieldFold nativeFieldFoldEncoding encBits := by
  have hp := ComputableInPolyTime.fst nativeFieldFoldContextEncoding (encList encBits)
  have hl : ComputableInPolyTime (fun p : NativeFieldFoldInput => p.2.reverse)
      nativeFieldFoldEncoding (encList encBits) := by unfold nativeFieldFoldEncoding; fun_prop
  have he : ComputableInPolyTime (fun p : NativeFieldFoldInput => p.1.2.1)
      nativeFieldFoldEncoding encUnary := by
    unfold nativeFieldFoldEncoding nativeFieldFoldContextEncoding nativeFieldParamsEncoding
    fun_prop
  have hb : PolyBounded (fun p => (nativeFieldFoldEncoding p).length)
      (fun p => p.1.2.1) := by simpa only [encUnary_apply, List.length_replicate] using
    he.polyBounded_length
  exact ComputableInPolyTime.foldlWith (step := nativeFieldFoldStep) hp hl
    (nativeFieldFoldInit_polytime.comp hp) nativeFieldFoldStep_polytime hb
    (fun p i _ => by
      simp only [encBits_apply]
      apply nativeFieldFold_length_le
      cases b : p.1.1 <;> simp [nativeFieldFoldInit, b, nativeBinaryOne])

theorem nativeFieldFold_add_counted {h s n : ℕ}
    (m : Vector (ZMod 2) (fieldExponent h s + 1))
    (hm : searchBinaryModulus (fieldExponent h s) = some m)
    (f : Fin n → FieldCheckExpr (BinaryVerifierSymbol h s)) :
    let _ := searchedExecutableBinaryField h s m hm
    nativeFieldFold ((false,fieldExponent h s,residueBoolWord m),
      List.ofFn (fun i => residueBoolWord (chargedFieldExpr m (f i)).1)) =
      residueBoolWord (chargedFieldExpr m (FieldCheckExpr.addFin n f)).1 := by
  let _ := searchedExecutableBinaryField h s m hm
  unfold nativeFieldFold
  simp only [List.foldl_reverse]
  induction n with
  | zero =>
    rw [List.ofFn_zero, List.foldr_nil, FieldCheckExpr.addFin, chargedFieldExpr]
    exact nativeBinaryZero_eq_residueBoolWord _
  | succ n ih =>
    rw [List.ofFn_succ, List.foldr_cons, ih, FieldCheckExpr.addFin]
    simp only [nativeFieldFoldStep, nativeResidueAddition_exact]
    rw [List.take_of_length_le (by simp [residueBoolWord])]
    rfl

theorem nativeFieldFold_mul_counted {h s n : ℕ}
    (m : Vector (ZMod 2) (fieldExponent h s + 1))
    (hm : searchBinaryModulus (fieldExponent h s) = some m)
    (f : Fin n → FieldCheckExpr (BinaryVerifierSymbol h s)) :
    let _ := searchedExecutableBinaryField h s m hm
    nativeFieldFold ((true,fieldExponent h s,residueBoolWord m),
      List.ofFn (fun i => residueBoolWord (chargedFieldExpr m (f i)).1)) =
      residueBoolWord (chargedFieldExpr m (FieldCheckExpr.mulFin n f)).1 := by
  let _ := searchedExecutableBinaryField h s m hm
  unfold nativeFieldFold
  simp only [List.foldl_reverse]
  induction n with
  | zero =>
    rw [List.ofFn_zero, List.foldr_nil, FieldCheckExpr.mulFin, chargedFieldExpr]
    exact nativeBinaryOne_eq_residueBoolWord _
  | succ n ih =>
    rw [List.ofFn_succ, List.foldr_cons, ih, FieldCheckExpr.mulFin]
    simp only [nativeFieldFoldStep, ite_true, nativeBinaryFieldMul_counted]
    rw [List.take_of_length_le (by simp [residueBoolWord])]
    rfl

end Papers.LowTotalDegree.Tuple
