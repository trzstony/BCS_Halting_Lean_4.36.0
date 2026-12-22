module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeChunks
public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeLayout
public import Papers.LowTotalDegree.TupleNativeBinaryEnumeration
import Mathlib.Tactic

/-! Enumerate actual outer and inner ambient points within a public
polynomial clamp, then split each flat word into coefficient coordinates. -/

@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitNativeAmbient

open Turing.MultiTapeTM Papers.LowTotalDegree.Tuple
open ProjectionPCPFieldBitChosenField ProjectionPCPFieldBitNativeLayout
open ProjectionPCPFieldBitNativePointCode ProjectionPCPFieldBitNativeChunks

def ambientBudget (n : ℕ) : ℕ := (n + 3) ^ 1600

set_option exponentiation.threshold 2048 in
-- The literal ambient enumeration exponent is the checked coarse 1600.
theorem ambientBudget_polytime : ComputableInPolyTime ambientBudget encUnary encUnary :=
  (ComputableInPolyTime.unary_pow 1600).comp
    (ComputableInPolyTime.unary_add' .id' (.const 3))

def ambientDim (p : ℕ × Bool) : ℕ := if p.2 then innerDim p.1 else outerDim p.1

theorem ambientDim_polytime :
    ComputableInPolyTime ambientDim (encPair encUnary encBool) encUnary := by
  unfold ambientDim
  exact (ComputableInPolyTime.snd _ _).ite
    (innerDim_polytime.comp (ComputableInPolyTime.fst _ _))
    (outerDim_polytime.comp (ComputableInPolyTime.fst _ _))

def ambientWidth (p : ℕ × Bool) : ℕ := fieldBits p.1 * ambientDim p

theorem ambientWidth_polytime :
    ComputableInPolyTime ambientWidth (encPair encUnary encBool) encUnary :=
  ComputableInPolyTime.unary_mul' (fieldBits_polytime.comp (ComputableInPolyTime.fst _ _))
    ambientDim_polytime

set_option exponentiation.threshold 2048 in
-- Keep the same coarse exponent when bounding the wire enumeration.
theorem ambientWidth_bound (p : ℕ × Bool) (hp : 2 < p.1) :
    2 ^ ambientWidth p ≤ nativeLayoutFieldBudget (ambientBudget p.1) := by
  have hmain : fieldSize p.1 ^ ambientDim p ≤ p.1 ^ 1600 := by
    cases h : p.2
    · simpa [ambientDim, h] using (chosen_outer_count p.1 hp).trans
        (Nat.pow_le_pow_right (by omega) (by decide : 50 ≤ 1600))
    · simpa [ambientDim, h] using chosen_inner_count p.1 hp
  calc
    _ = fieldSize p.1 ^ ambientDim p := pow_mul _ _ _
    _ ≤ p.1 ^ 1600 := hmain
    _ ≤ ambientBudget p.1 := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := by unfold nativeLayoutFieldBudget; omega

def rawAmbient (p : ℕ × Bool) : List (List Bool) :=
  nativeBoundedEnumeration (ambientBudget p.1, ambientWidth p)

set_option exponentiation.threshold 2048 in
-- The real enumerator is composed with the public polynomial clamp.
theorem rawAmbient_polytime :
    ComputableInPolyTime rawAmbient (encPair encUnary encBool) (encList encBits) :=
  nativeBoundedEnumeration_polytime.comp
    ((ambientBudget_polytime.comp (ComputableInPolyTime.fst _ _)).prod ambientWidth_polytime)

theorem rawAmbient_exact (p : ℕ × Bool) (hp : 2 < p.1) :
    rawAmbient p = (binaryTailVectors (ambientWidth p)).map residueBoolWord := by
  unfold rawAmbient
  rw [nativeBoundedEnumeration_exact (ambientWidth_bound p hp), chargedBinaryTails_exact]

def ambientPoints (p : ℕ × Bool) : List PointWords :=
  (rawAmbient p).map (fun v => chunks ((fieldBits p.1, ambientDim p), v))

theorem ambientPoints_polytime :
    ComputableInPolyTime ambientPoints (encPair encUnary encBool)
      (encList pointWordsEncoding) := by
  apply ComputableInPolyTime.mapWithInput rawAmbient_polytime
  apply chunks_polytime.comp
  change ComputableInPolyTime _ _ (encPair (encPair encUnary encUnary) encBits)
  exact (((fieldBits_polytime.comp (ComputableInPolyTime.fst _ _)).comp
    (ComputableInPolyTime.fst _ _)).prod (ambientDim_polytime.comp
      (ComputableInPolyTime.fst _ _))).prod (ComputableInPolyTime.snd _ _)

end Papers.LowTotalDegree.ProjectionPCPFieldBitNativeAmbient
