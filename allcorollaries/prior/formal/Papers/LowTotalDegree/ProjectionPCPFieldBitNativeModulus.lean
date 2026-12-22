module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeLayout
public import Papers.LowTotalDegree.TupleNativeBinaryModulus
import Mathlib.Tactic

/-! Run the checked native binary modulus search at the exact exponent
of the short projection verifier. -/

@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitNativeModulus

open Turing.MultiTapeTM
open ProjectionPCPFieldBitChosenField ProjectionPCPFieldBitNumerics
open ProjectionPCPFieldBitNativeLayout

def modulusBudget (n : ℕ) : ℕ := (n + 3) ^ 25

def chosenModulus (n : ℕ) : Option (List Bool) :=
  (Tuple.nativeSearchModulus ∘ fun x => (modulusBudget x, fieldBits x)) n

theorem modulusBudget_polytime : ComputableInPolyTime modulusBudget encUnary encUnary :=
  (ComputableInPolyTime.unary_pow 25).comp
    (ComputableInPolyTime.unary_add' .id' (.const 3))

private theorem nativeInput_polytime :
    ComputableInPolyTime (fun n => (modulusBudget n, fieldBits n)) encUnary
      Tuple.nativeEnumerationEncoding :=
  modulusBudget_polytime.prod fieldBits_polytime

theorem chosenModulus_polytime :
    ComputableInPolyTime chosenModulus encUnary (encOption encBits) := by
  exact ComputableInPolyTime.comp (f := Tuple.nativeSearchModulus)
    (g := fun n : ℕ => (modulusBudget n, fieldBits n))
    Tuple.nativeSearchModulus_polytime nativeInput_polytime

theorem chosenModulus_counted {n : ℕ} (hn : 2 < n) :
    chosenModulus n = (Tuple.chargedSearchModulus (fieldBits n)).1.map Tuple.residueBoolWord := by
  apply Tuple.nativeSearchModulus_counted
  calc
    _ ≤ base n ^ 25 := fieldSize_le n hn
    _ ≤ modulusBudget n := Nat.pow_le_pow_left ((clog_two_le n).trans (by omega)) _
    _ ≤ _ := by unfold Tuple.nativeLayoutFieldBudget; omega

theorem chosenFieldWords_bound {n : ℕ} (hn : 2 < n) :
    2 ^ fieldBits n ≤ Tuple.nativeLayoutFieldBudget (modulusBudget n) := by
  calc
    _ ≤ base n ^ 25 := fieldSize_le n hn
    _ ≤ modulusBudget n := Nat.pow_le_pow_left ((clog_two_le n).trans (by omega)) _
    _ ≤ _ := by unfold Tuple.nativeLayoutFieldBudget; omega

def chosenFieldWords (n : ℕ) : List (List Bool) :=
  Tuple.nativeBoundedEnumeration (modulusBudget n, fieldBits n)

theorem chosenFieldWords_polytime :
    ComputableInPolyTime chosenFieldWords encUnary (encList encBits) :=
  Tuple.nativeBoundedEnumeration_polytime.comp nativeInput_polytime

theorem chosenFieldWords_exact {n : ℕ} (hn : 2 < n) :
    chosenFieldWords n = (Tuple.binaryTailVectors (fieldBits n)).map Tuple.residueBoolWord := by
  unfold chosenFieldWords
  rw [Tuple.nativeBoundedEnumeration_exact (chosenFieldWords_bound hn),
    Tuple.chargedBinaryTails_exact]

end Papers.LowTotalDegree.ProjectionPCPFieldBitNativeModulus
