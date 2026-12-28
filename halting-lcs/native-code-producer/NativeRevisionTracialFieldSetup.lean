import NativeRevisionTracialKernelFieldSetup
import NativeCVYLines
import Papers.LowTotalDegree.BCSHalting.HaltingLCSWeightedBitConcrete
import Papers.LowTotalDegree.BCSHalting.CVYBitConcreteSoundness
import NativeRevisionTracialField
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-! Actual minimum-field selection and enumerators for the December revision.
The generic checked search and bounded enumeration are unchanged. -/
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 2048

namespace HaltingLCS.NativeRevisionTracialFieldSetup

open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting CVY Weighted
open Polynomial Turing.MultiTapeTM ComputableInPolyTime
open NativeFieldMasks NativeCVYLines



namespace Bit

def target (n : ℕ) : ℕ := (bitOuterTestDegree n + 1)^2

theorem target_polytime : ComputableInPolyTime target encUnary encNat := by
  have hi : ComputableInPolyTime bitInnerDim encUnary encUnary := by
    refine (manuscriptDim_polytime.comp
      (id'.prod (const (encOut := encBool) true))).of_enc_eq ?_
    intro n
    simp [Function.comp_apply,manuscriptDim]
  have hd : ComputableInPolyTime bitOuterTestDegree encUnary encNat :=
    binary_mul' (unary_to_binary.comp hi)
      (binary_two_pow.comp (unary_sub' hi (const 1)))
  have hb := binary_add' hd (const 1)
  refine (binary_mul.comp (hb.prod hb)).of_enc_eq ?_
  intro n
  simp only [target,pow_two,Function.comp_apply]

def width (n : ℕ) : ℕ := (target n - 1).size

theorem width_polytime : ComputableInPolyTime width encUnary encUnary :=
  binary_size.comp (binary_sub' target_polytime (const 1))

theorem target_le_old (n : ℕ) : target n ≤ manuscriptTarget n := by
  unfold target manuscriptTarget
  apply le_max_of_le_right
  have h : 1 ≤ 8 * (bitOuterDim n + bitInnerDim n + 1) := by omega
  simpa only [one_mul] using Nat.mul_le_mul_right ((bitOuterTestDegree n+1)^2) h

theorem width_le_old (n : ℕ) : width n ≤ manuscriptFieldBits n := by
  unfold width manuscriptFieldBits
  apply Nat.size_le.mpr
  have h := (target_le_old n).trans (Nat.le_pow_clog (by decide : 1 < 2) (manuscriptTarget n))
  have ht : 0 < target n := by unfold target; positivity
  omega

theorem enumeration_bound (n : ℕ) :
    2^width n ≤ Tuple.nativeLayoutFieldBudget (manuscriptBudget n) :=
  (Nat.pow_le_pow_right (by decide) (width_le_old n)).trans
    (manuscriptScalarBudget_admits (n,true))

def modulus (n : ℕ) : Option (List Bool) :=
  Tuple.nativeSearchModulus (manuscriptBudget n, width n)

def fieldWords (n : ℕ) : List (List Bool) :=
  Tuple.nativeBoundedEnumeration (manuscriptBudget n, width n)

theorem modulus_polytime : ComputableInPolyTime modulus encUnary (encOption encBits) :=
  Tuple.nativeSearchModulus_polytime.comp (manuscriptBudget_polytime.prod width_polytime)

theorem fieldWords_polytime : ComputableInPolyTime fieldWords encUnary (encList encBits) :=
  Tuple.nativeBoundedEnumeration_polytime.comp (manuscriptBudget_polytime.prod width_polytime)

theorem modulus_exact (n : ℕ) :
    modulus n = (Tuple.searchBinaryModulus (width n)).map Tuple.residueBoolWord := by
  rw [modulus, Tuple.nativeSearchModulus_counted (enumeration_bound n),
    Tuple.chargedSearchModulus_exact]

theorem fieldWords_exact (n : ℕ) :
    fieldWords n = (Tuple.binaryTailVectors (width n)).map Tuple.residueBoolWord := by
  rw [fieldWords, Tuple.nativeBoundedEnumeration_exact (enumeration_bound n),
    Tuple.chargedBinaryTails_exact]

theorem target_ge_two (n : ℕ) : 2 ≤ target n := by
  have h := bitGridSide_ge_four n
  have hn : 0 < bitOuterDim n := bitOuterDim_pos n
  have h0 : bitOuterDim n ≤ bitOuterTestDegree n := outerDim_le_testDegree n
  unfold target
  nlinarith

theorem width_exact (n : ℕ) : width n = Nat.clog 2 (target n) := by
  have hn := target_ge_two n
  have hclog : Nat.clog 2 (target n) = (target n - 1).size := by
    have hmin := Nat.le_pow_clog (by decide : 1 < 2) (target n)
    have hsize := Nat.lt_size_self (target n - 1)
    exact le_antisymm (Nat.clog_le_of_le_pow (by omega)) (Nat.size_le.mpr (by omega))
  exact hclog.symm

theorem width_pos (n : ℕ) : 0 < width n := by
  rw [width_exact]
  exact Nat.clog_pos (by decide) (by have := target_ge_two n; omega)

theorem order_ge (n : ℕ) : target n ≤ 2^width n := by
  rw [width_exact]
  exact Nat.le_pow_clog (by decide) _

theorem order_lt (n : ℕ) : 2^width n < 2*target n := by
  have he : width n = fieldWidth (target n) := by
    rw [width_exact,fieldWidth,max_eq_right (target_ge_two n)]
  rw [he]
  exact (order_lt_double (target n)).trans_eq (by rw [max_eq_right (target_ge_two n)])

theorem grid_room (n : ℕ) : bitGridSide n ≤ 2^width n := by
  have hg := bitGridSide_ge_four n
  have hdim : 1 ≤ bitOuterDim n := bitOuterDim_pos n
  have h := Nat.mul_le_mul_right (bitGridSide n-1) hdim
  have hd : bitGridSide n-1 ≤ bitOuterDegree n := by
    simpa only [one_mul,Nat.mul_comm,bitOuterDegree] using h
  have hb : bitOuterDegree n ≤ bitOuterTestDegree n := degree_le_bitLiftBound _
  have hside : bitGridSide n ≤ bitOuterTestDegree n + 1 := by omega
  refine le_trans (hside.trans ?_) (order_ge n)
  unfold target
  nlinarith

theorem field_condition (n : ℕ) :
    (max (bitInnerDim n) (2*bitInnerDim n+1) ≤ 2^width n ∧
      (bitInnerDim n+1)^2 ≤ 2*(2^width n)) ∧
    (max (bitOuterDim n) (2*bitOuterTestDegree n+1) ≤ 2^width n ∧
      (bitOuterTestDegree n+1)^2 ≤ 2*(2^width n)) := by
  apply NativeRevisionTracialField.cvy_field
  · exact outerDim_le_testDegree n
  · exact bitInnerDim_le_outerDegree n
  · exact order_ge n

theorem selected (n : ℕ) :
    ∃ v : Vector (ZMod 2) (width n+1),
      modulus n = some (Tuple.residueBoolWord v) ∧
      (Tuple.polynomialFromWire v.get).Monic ∧
      Irreducible (Tuple.polynomialFromWire v.get) ∧
      (Tuple.polynomialFromWire v.get).natDegree = width n := by
  obtain ⟨v,hv⟩ := searchModulus_complete_any (width_pos n)
  exact ⟨v, by simp [modulus_exact, hv], Tuple.searchBinaryModulus_sound (width_pos n) hv⟩

end Bit

end HaltingLCS.NativeRevisionTracialFieldSetup
#print axioms HaltingLCS.NativeRevisionTracialFieldSetup.Bit.selected
#print axioms HaltingLCS.NativeRevisionTracialFieldSetup.Bit.modulus_polytime
