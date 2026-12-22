module

public import Papers.LowTotalDegree.TupleNativeBinaryModulus
import Mathlib.Tactic

/-! Compute the public layout's exact field exponent and run its literal
native modulus search. No abstract field code is taken as an input. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Turing.MultiTapeTM

private theorem clog_two_eq_pred_size {n : ℕ} (hn : 0 < n) :
    Nat.clog 2 n = (n - 1).size := by
  have hmin := Nat.le_pow_clog (by decide : 1 < 2) n
  have hsize := Nat.lt_size_self (n - 1)
  refine le_antisymm (Nat.clog_le_of_le_pow (by omega)) (Nat.size_le.mpr (by omega))

theorem nativeFieldExponent_polytime :
    ComputableInPolyTime (fun p : ℕ × ℕ => fieldExponent p.1 p.2)
      nativeEnumerationEncoding encUnary := by
  have hs : ComputableInPolyTime (fun p : ℕ × ℕ => fieldTarget p.1 p.2 - 1)
      nativeEnumerationEncoding encUnary := by
    unfold fieldTarget nativeEnumerationEncoding
    fun_prop
  have h := ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.unary_to_binary.comp hs)
  refine h.of_enc_eq (fun p => ?_)
  have hp : 0 < fieldTarget p.1 p.2 :=
    lt_of_lt_of_le (by omega : 0 < 3200 * (4 * p.1 + 1)) (le_max_left _ _)
  simp only [fieldExponent, clog_two_eq_pred_size hp, Function.comp_apply]

/-- Output the exact public exponent together with the first accepted monic modulus. -/
def nativeLayoutFieldSetup (p : ℕ × ℕ) : ℕ × Option (List Bool) :=
  let e := fieldExponent p.1 p.2
  (e,nativeSearchModulus (p.1,e))

theorem nativeLayoutFieldSetup_polytime :
    ComputableInPolyTime nativeLayoutFieldSetup nativeEnumerationEncoding
      (encPair encUnary (encOption encBits)) := by
  have hh : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) nativeEnumerationEncoding encUnary := by
    unfold nativeEnumerationEncoding
    fun_prop
  have hp : ComputableInPolyTime (fun p : ℕ × ℕ => (p.1,fieldExponent p.1 p.2))
      nativeEnumerationEncoding nativeEnumerationEncoding := hh.prod nativeFieldExponent_polytime
  exact nativeFieldExponent_polytime.prod (nativeSearchModulus_polytime.comp hp)

theorem nativeLayoutFieldSetup_counted {h s : ℕ} (hs : s ≤ h) :
    nativeLayoutFieldSetup (h,s) =
      (fieldExponent h s,(chargedSearchModulus (fieldExponent h s)).1.map residueBoolWord) := by
  exact congrArg (Prod.mk (fieldExponent h s)) (nativeSearchModulus_actual hs)

theorem nativeLayoutFieldSetup_succeeds {h s : ℕ} (hs : s ≤ h) :
    ∃ m : Vector (ZMod 2) (fieldExponent h s + 1),
      nativeLayoutFieldSetup (h,s) = (fieldExponent h s,some (residueBoolWord m)) ∧
        (chargedSearchModulus (fieldExponent h s)).1 = some m := by
  obtain ⟨m, hm⟩ := searchBinaryModulus_complete h s
  rw [← chargedSearchModulus_exact] at hm
  exact ⟨m, by rw [nativeLayoutFieldSetup_counted hs,hm]; rfl, hm⟩

end Papers.LowTotalDegree.Tuple
